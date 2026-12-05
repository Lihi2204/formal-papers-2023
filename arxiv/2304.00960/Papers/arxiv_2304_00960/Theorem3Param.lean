module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihong He, Xiaoxia Wang, "Two curious
   q-supercongruences and their extensions", arXiv:2304.00960, https://arxiv.org/abs/2304.00960,
   DOI: https://doi.org/10.1515/forum-2023-0164. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00960.Bridge
import PaperLib.Analysis.QCalculus.KarlssonMinton

/-!
# Parametric Karlsson--Minton Infrastructure for Theorem 4.2 and Theorem 1.2

Shared exponent arithmetic and unified symmetric-set Karlsson--Minton evaluation for He and Wang
(`arXiv:2304.00960`), *Two curious $q$-supercongruences and their extensions*.

## Main declarations

* `Papers.arxiv_2304_00960.expA`, `expA_def`, `expA_eq_of_add_eq_mul`, `expA_eq_of_modeq`,
  `expA_sub_pos`, `expA_one_sub_one`, `expA_three_one_sub_one`.
* `Papers.arxiv_2304_00960.symmTerm`, `symmTerm_def`, `symmLHS`, `symmLHS_def`, `symmRHS`,
  `symmRHS_def`, `symmLHS_inv`, `symmRHS_inv`.
* `Papers.arxiv_2304_00960.coprime_add_eq_mul_right`, `km_denom_ne_zero`,
  `km_q_denom_ne_zero`, `modeq_nat_mul`, `eval_qPow_of_symmSet`.

## Source correspondence

* `main.tex`:
  - Exponent $A(d, n, r)$ (Theorem 1.2 `(1.7)`, `(3.3)`, Theorem 4.1 `(4.1)`, Theorem 4.2 `(4.2)`,
    `main.tex:154, 371, 394`): `expA` and specializations.
  - Karlsson--Minton evaluation and $a \leftrightarrow a^{-1}$ symmetry
    (`main.tex:335-384, 408-448`): `eval_qPow_of_symmSet`, `symmLHS_inv`, `symmRHS_inv`.
-/

public section

namespace Papers.arxiv_2304_00960

/-! ### Exponent `expA` and Closed-Form Bounds -/

section ExpA

/-- Exponent $A(d, n, r) = [d(d+n)(n+r) + dn(r-1) - (n+r)^2]/(2d) - r(r+1)/2$. -/
@[expose] def expA (d n r : ℕ) : ℤ :=
  ((d : ℤ) * (d + n) * (n + r) + (d : ℤ) * n * ((r : ℤ) - 1) -
      ((n + r : ℕ) : ℤ) ^ 2) / (2 * (d : ℤ)) -
    ((r : ℤ) * (r + 1)) / 2

/-- Definitional unfolding of `expA`. -/
theorem expA_def (d n r : ℕ) :
    expA d n r =
      ((d : ℤ) * (d + n) * (n + r) + (d : ℤ) * n * ((r : ℤ) - 1) -
          ((n + r : ℕ) : ℤ) ^ 2) / (2 * (d : ℤ)) -
        ((r : ℤ) * (r + 1)) / 2 := rfl

private lemma two_mul_div_two_nat (k : ℕ) :
    (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * (k + 1) := by
  exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

private lemma two_mul_pred_div_two_nat (k : ℕ) :
    (2 : ℤ) * ((k * (k - 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  rcases k with _ | k
  · simp
  · have h := Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
    rw [← show ((k + 1 - 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) - 1 by omega]
    exact_mod_cast h

/-- Closed-form identity for `expA d n r` when `n + r = m * d`. -/
theorem expA_eq_of_add_eq_mul {d n r m : ℕ} (hd : 0 < d) (hmul : n + r = m * d) :
    expA d n r = (d : ℤ) * ((d : ℤ) - 1) * ((m * (m + 1) / 2 : ℕ) : ℤ) - (r : ℤ) ^ 2 := by
  have hm2 := two_mul_div_two_nat m
  have hr2 := two_mul_pred_div_two_nat r
  have hr2' := two_mul_div_two_nat r
  have hnr : (n : ℤ) + (r : ℤ) = (m : ℤ) * (d : ℤ) := by exact_mod_cast hmul
  have hn_eq : (n : ℤ) = (m : ℤ) * (d : ℤ) - (r : ℤ) := by omega
  have hnum :
      (d : ℤ) * (d + n) * (n + r) + (d : ℤ) * n * ((r : ℤ) - 1) - ((n + r : ℕ) : ℤ) ^ 2 =
        (2 * (d : ℤ)) *
          ((d : ℤ) * ((d : ℤ) - 1) * ((m * (m + 1) / 2 : ℕ) : ℤ) -
            ((r * (r - 1) / 2 : ℕ) : ℤ)) := by
    rw [Nat.cast_add, hnr, hn_eq]
    linear_combination -((d : ℤ) ^ 2 * ((d : ℤ) - 1)) * hm2 + (d : ℤ) * hr2
  have hr_div : ((r : ℤ) * ((r : ℤ) + 1)) / 2 = ((r * (r + 1) / 2 : ℕ) : ℤ) := by
    rw [← hr2']; exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [expA_def, hnum, Int.mul_ediv_cancel_left _ (by omega), hr_div]
  linarith

/-- Closed-form natural-number difference formula for `expA d n r` when
`(n : ℤ) ≡ -(r : ℤ) [ZMOD d]` and `1 ≤ r < d`. -/
theorem expA_eq_of_modeq {d n r : ℕ} (hr : 1 ≤ r) (hdr : r < d)
    (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) :
    expA d n r =
      ((d * (d - 1) * (((n + r) / d) * ((n + r) / d + 1) / 2) - r ^ 2 : ℕ) : ℤ) := by
  have hdvd : d ∣ n + r := Int.natCast_dvd_natCast.mp
    (by simpa [sub_neg_eq_add] using hmod.symm.dvd)
  set m := (n + r) / d
  have hmul : n + r = m * d := (Nat.div_mul_cancel hdvd).symm
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
  have hm_tri : 1 ≤ m * (m + 1) / 2 := Nat.div_pos (by nlinarith) (by decide)
  have hle : r ^ 2 ≤ d * (d - 1) * (m * (m + 1) / 2) := calc
    r ^ 2 ≤ r * (r + 1) := by nlinarith
    _ ≤ (d - 1) * d := Nat.mul_le_mul (by omega) (by omega)
    _ = d * (d - 1) := Nat.mul_comm _ _
    _ ≤ d * (d - 1) * (m * (m + 1) / 2) := Nat.le_mul_of_pos_right _ hm_tri
  rw [expA_eq_of_add_eq_mul (by omega) hmul, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_pow, show ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 by omega]

/-- Strict positivity $0 < A(d, n, r) - r$ for all $1 \le r < d$, $n > 1$, and
$n \equiv -r \pmod d$. -/
theorem expA_sub_pos {d n r : ℕ} (hr : 1 ≤ r) (hdr : r < d) (hn : 1 < n)
    (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) : (0 : ℤ) < expA d n r - r := by
  have hdvd : d ∣ n + r := Int.natCast_dvd_natCast.mp
    (by simpa [sub_neg_eq_add] using hmod.symm.dvd)
  set m := (n + r) / d; have hmul : n + r = m * d := (Nat.div_mul_cancel hdvd).symm
  rw [expA_eq_of_add_eq_mul (by omega) hmul, ← show ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 by omega]
  suffices hlt : r ^ 2 + r < d * (d - 1) * (m * (m + 1) / 2) by
    have hlt' : (r : ℤ) ^ 2 + r <
        (d : ℤ) * ((d - 1 : ℕ) : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hlt
    linarith
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hm1 : m = 1 := by
      have : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
      omega
    rw [hm1, one_mul] at hmul; rw [hm1]
    have hle : (r + 1) * (r + 2) ≤ (d - 1) * d := Nat.mul_le_mul (by omega) (by omega)
    rw [show 1 * (1 + 1) / 2 = 1 by decide, mul_one]; nlinarith
  · have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have hdd : r * (r + 1) ≤ d * (d - 1) := by
      rw [Nat.mul_comm d (d - 1)]; exact Nat.mul_le_mul (by omega) (by omega)
    have h3 : r * (r + 1) * 3 ≤ d * (d - 1) * (m * (m + 1) / 2) :=
      Nat.mul_le_mul hdd (by nlinarith)
    nlinarith

/-- Closed-form specialization of `expA d n 1 - 1`. -/
theorem expA_one_sub_one (d n : ℕ) :
    expA d n 1 - 1 =
      ((d : ℤ) * (d + n) * (n + 1) - ((n + 1 : ℕ) : ℤ) ^ 2) / (2 * (d : ℤ)) - 2 := by
  rw [expA_def]
  have h1 : ((1 : ℤ) - 1) = 0 := by ring
  have h2 : ((1 : ℤ) * (1 + 1)) / 2 = 1 := by norm_num
  simp only [Nat.cast_one, h1, mul_zero, add_zero, h2]; ring

/-- Closed-form specialization `expA 3 n 1 - 1 = (n ^ 2 + 5 * n - 2) / 3`. -/
theorem expA_three_one_sub_one (n : ℕ) :
    expA 3 n 1 - 1 = ((n : ℤ) ^ 2 + 5 * n - 2) / 3 := by
  rw [expA_one_sub_one]
  have hnum : ((3 : ℕ) : ℤ) * (((3 : ℕ) : ℤ) + n) * (n + 1) - ((n + 1 : ℕ) : ℤ) ^ 2 =
      2 * ((n : ℤ) ^ 2 + 5 * n + 4) := by push_cast; ring
  rw [hnum, show (2 * ((3 : ℕ) : ℤ)) = 2 * 3 from rfl, Int.mul_ediv_mul_of_pos _ _ (by norm_num)]
  rw [show (n : ℤ) ^ 2 + 5 * n - 2 = ((n : ℤ) ^ 2 + 5 * n + 4) + (-2) * 3 by ring,
    Int.add_mul_ediv_right _ _ (by norm_num)]
  ring

end ExpA

/-! ### Unified Symmetric-Set Sums and $a \leftrightarrow a^{-1}$ Symmetry -/

section SymmSetDefs

/-- General `k`-th summand of the parametric hypergeometric sum associated with a symmetric set
`S ⊆ Finset.range d`. -/
@[expose] noncomputable def symmTerm {K : Type*} [Field K] (q a : K)
    (d r : ℕ) (S : Finset ℕ) (k : ℕ) : K :=
  (∏ j ∈ Finset.range d,
      TauCeti.qPochhammer
        (a ^ ((d : ℤ) - 1 - 2 * (j : ℤ)) *
          q ^ (if j ∈ S then (r : ℤ) else (d + r : ℤ)))
        (q ^ (d : ℤ)) k) * (q ^ (d : ℤ)) ^ k /
    (TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) k *
      ∏ j ∈ Finset.Icc 1 (d - 1),
        TauCeti.qPochhammer (a ^ ((d : ℤ) - 2 * (j : ℤ)) * q ^ (d : ℤ))
          (q ^ (d : ℤ)) k)

/-- Definitional unfolding of `symmTerm`. -/
theorem symmTerm_def {K : Type*} [Field K] (q a : K) (d r : ℕ) (S : Finset ℕ) (k : ℕ) :
    symmTerm q a d r S k =
      (∏ j ∈ Finset.range d,
          TauCeti.qPochhammer
            (a ^ ((d : ℤ) - 1 - 2 * (j : ℤ)) *
              q ^ (if j ∈ S then (r : ℤ) else (d + r : ℤ)))
            (q ^ (d : ℤ)) k) * (q ^ (d : ℤ)) ^ k /
        (TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) k *
          ∏ j ∈ Finset.Icc 1 (d - 1),
            TauCeti.qPochhammer (a ^ ((d : ℤ) - 2 * (j : ℤ)) * q ^ (d : ℤ))
              (q ^ (d : ℤ)) k) := rfl

/-- Left-hand parametric sum associated with `S ⊆ Finset.range d`. -/
@[expose] noncomputable def symmLHS {K : Type*} [Field K] (q a : K)
    (d r n : ℕ) (S : Finset ℕ) : K :=
  ∑ k ∈ Finset.range n, symmTerm q a d r S k

/-- Definitional unfolding of `symmLHS`. -/
theorem symmLHS_def {K : Type*} [Field K] (q a : K) (d r n : ℕ) (S : Finset ℕ) :
    symmLHS q a d r n S = ∑ k ∈ Finset.range n, symmTerm q a d r S k := rfl

/-- Right-hand parametric product associated with `S ⊆ Finset.range d`. -/
@[expose] noncomputable def symmRHS {K : Type*} [Field K] (q a : K)
    (d r n : ℕ) (S : Finset ℕ) : K :=
  (∏ j ∈ S, (1 - a ^ ((d : ℤ) - 1 - 2 * (j : ℤ)) * q ^ (r : ℤ))) *
    TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) (n - 1 - (n + r) / d) *
    q ^ (expA d n r - r) /
    ((-1 : K) ^ (n - 1 - (n + r) / d) *
      ∏ j ∈ Finset.Icc 1 (d - 1),
        TauCeti.qPochhammer (a ^ ((d : ℤ) - 2 * (j : ℤ)) * q ^ (d : ℤ))
          (q ^ (d : ℤ)) ((n + r) / d))

/-- Definitional unfolding of `symmRHS`. -/
theorem symmRHS_def {K : Type*} [Field K] (q a : K) (d r n : ℕ) (S : Finset ℕ) :
    symmRHS q a d r n S =
      (∏ j ∈ S, (1 - a ^ ((d : ℤ) - 1 - 2 * (j : ℤ)) * q ^ (r : ℤ))) *
        TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) (n - 1 - (n + r) / d) *
        q ^ (expA d n r - r) /
        ((-1 : K) ^ (n - 1 - (n + r) / d) *
          ∏ j ∈ Finset.Icc 1 (d - 1),
            TauCeti.qPochhammer (a ^ ((d : ℤ) - 2 * (j : ℤ)) * q ^ (d : ℤ))
              (q ^ (d : ℤ)) ((n + r) / d)) := rfl

private lemma inv_zpow_symm_range {K : Type*} [Field K] (a : K) {d j : ℕ} (hj : j < d) :
    (a⁻¹) ^ ((d : ℤ) - 1 - 2 * (j : ℤ)) =
      a ^ ((d : ℤ) - 1 - 2 * ((d - 1 - j : ℕ) : ℤ)) := by
  rw [show ((d - 1 - j : ℕ) : ℤ) = (d : ℤ) - 1 - (j : ℤ) by omega,
    show (d : ℤ) - 1 - 2 * ((d : ℤ) - 1 - (j : ℤ)) = -((d : ℤ) - 1 - 2 * (j : ℤ)) by ring,
    inv_zpow, zpow_neg]

private lemma inv_zpow_symm_Icc {K : Type*} [Field K] (a : K) {d j : ℕ} (hj : j ≤ d) :
    (a⁻¹) ^ ((d : ℤ) - 2 * (j : ℤ)) = a ^ ((d : ℤ) - 2 * ((d - j : ℕ) : ℤ)) := by
  rw [show ((d - j : ℕ) : ℤ) = (d : ℤ) - (j : ℤ) by omega,
    show (d : ℤ) - 2 * ((d : ℤ) - (j : ℤ)) = -((d : ℤ) - 2 * (j : ℤ)) by ring,
    inv_zpow, zpow_neg]

private lemma symm_denom_prod_inv {K : Type*} [Field K] (q a : K) (d k : ℕ) :
    (∏ j ∈ Finset.Icc 1 (d - 1),
        TauCeti.qPochhammer ((a⁻¹) ^ ((d : ℤ) - 2 * (j : ℤ)) * q ^ (d : ℤ))
          (q ^ (d : ℤ)) k) =
      ∏ j ∈ Finset.Icc 1 (d - 1),
        TauCeti.qPochhammer (a ^ ((d : ℤ) - 2 * (j : ℤ)) * q ^ (d : ℤ))
          (q ^ (d : ℤ)) k :=
  Finset.prod_bij (fun j _ ↦ d - j)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; exact ⟨d - j, by rw [Finset.mem_Icc]; omega, by omega⟩)
    (fun j hj ↦ by
      rw [inv_zpow_symm_Icc a (Nat.le_trans (Finset.mem_Icc.mp hj).2 (Nat.sub_le d 1))])

/-- Symmetry of `symmLHS` under $a \leftrightarrow a^{-1}$. -/
theorem symmLHS_inv {K : Type*} [Field K] (q a : K) (d r n : ℕ)
    {S : Finset ℕ} (hS_symm : ∀ j ∈ Finset.range d, j ∈ S ↔ d - 1 - j ∈ S) :
    symmLHS q a⁻¹ d r n S = symmLHS q a d r n S := by
  simp only [symmLHS_def, symmTerm_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnum : (∏ j ∈ Finset.range d, TauCeti.qPochhammer
        ((a⁻¹) ^ ((d : ℤ) - 1 - 2 * (j : ℤ)) *
          q ^ (if j ∈ S then (r : ℤ) else (d + r : ℤ))) (q ^ (d : ℤ)) k) =
      ∏ j ∈ Finset.range d, TauCeti.qPochhammer (a ^ ((d : ℤ) - 1 - 2 * (j : ℤ)) *
        q ^ (if j ∈ S then (r : ℤ) else (d + r : ℤ))) (q ^ (d : ℤ)) k :=
    Finset.prod_bij (fun j _ ↦ d - 1 - j)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj
                     exact ⟨d - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun j hj ↦ by rw [inv_zpow_symm_range a (Finset.mem_range.mp hj),
        if_congr (hS_symm j hj) rfl rfl])
  rw [hnum, symm_denom_prod_inv q a]

/-- Symmetry of `symmRHS` under $a \leftrightarrow a^{-1}$. -/
theorem symmRHS_inv {K : Type*} [Field K] (q a : K) (d r n : ℕ)
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.range d)
    (hS_symm : ∀ j ∈ Finset.range d, j ∈ S ↔ d - 1 - j ∈ S) :
    symmRHS q a⁻¹ d r n S = symmRHS q a d r n S := by
  simp only [symmRHS_def]
  have hnum : (∏ j ∈ S, (1 - (a⁻¹) ^ ((d : ℤ) - 1 - 2 * (j : ℤ)) * q ^ (r : ℤ))) =
      ∏ j ∈ S, (1 - a ^ ((d : ℤ) - 1 - 2 * (j : ℤ)) * q ^ (r : ℤ)) :=
    Finset.prod_bij (fun j _ ↦ d - 1 - j) (fun j hj ↦ (hS_symm j (hS_sub hj)).mp hj)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := Finset.mem_range.mp (hS_sub hj₁); have := Finset.mem_range.mp (hS_sub hj₂); omega)
      (fun j hj ↦ by have := Finset.mem_range.mp (hS_sub hj)
                     exact ⟨d - 1 - j, (hS_symm j (hS_sub hj)).mp hj, by omega⟩)
      (fun j hj ↦ by rw [inv_zpow_symm_range a (Finset.mem_range.mp (hS_sub hj))])
  rw [hnum, symm_denom_prod_inv q a]

end SymmSetDefs

/-! ### Karlsson--Minton Evaluation at $a = q^{\pm n}$ -/

section SymmSetKM

/-- Coprimality transfer `d.Coprime r → n + r = m * d → d.Coprime n`. -/
theorem coprime_add_eq_mul_right {d r n m : ℕ} (hcop : d.Coprime r) (hmul : n + r = m * d) :
    d.Coprime n := by
  refine Nat.coprime_of_dvd fun p hp hd hn ↦ ?_
  have hr : p ∣ r := by
    have hle : n ≤ m * d := by omega
    rw [show r = m * d - n by omega]; exact Nat.dvd_sub (dvd_mul_of_dvd_right hd m) hn
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hd hr)

/-- Nonvanishing of shifted $q$-Pochhammer denominators at $a = q^{\pm n}$ when `d.Coprime n`. -/
theorem km_denom_ne_zero {d n k : ℕ} (hcop : d.Coprime n) (hk : k ≤ n - 1) (s : ℤ) :
    TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((d : ℤ) - s * (n : ℤ)))
      ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ≠ 0 := by
  refine qPochhammer_X_zpow_ne_zero fun l hl h0 ↦ ?_
  have hdvdZ : (n : ℤ) ∣ ((d * (l + 1) : ℕ) : ℤ) := ⟨s, by push_cast; linarith⟩
  have hnl : n ∣ l + 1 := hcop.symm.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hdvdZ)
  exact absurd (Nat.le_of_dvd (Nat.succ_pos l) hnl) (not_le_of_gt (by omega))

/-- Nonvanishing of $(q^d; q^d)_k$ in $\mathbb{Q}(q)$ for `0 < d`. -/
theorem km_q_denom_ne_zero {d : ℕ} (hd : 0 < d) (k : ℕ) :
    TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
      ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ≠ 0 := by
  refine qPochhammer_X_zpow_ne_zero fun l _ ↦ ?_
  have : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  nlinarith

/-- Decomposition of $n + r = m d$ and bounds on $m = (n + r) / d$. -/
theorem modeq_nat_mul {d n r : ℕ} (hr : 1 ≤ r) (hdr : r < d) (hn : 1 < n)
    (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) :
    let m := (n + r) / d
    n + r = m * d ∧ 1 ≤ m ∧ m ≤ n - 1 ∧ m < n := by
  intro m
  have hdvd : d ∣ n + r := Int.natCast_dvd_natCast.mp
    (by simpa [sub_neg_eq_add] using hmod.symm.dvd)
  have hmul : n + r = m * d := (Nat.div_mul_cancel hdvd).symm
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
  have hmn1 : m ≤ n - 1 := by
    rcases eq_or_lt_of_le hm1 with hm_eq | hm_gt
    · omega
    · have hmul_sub : r + 1 ≤ m * (d - 1) := by zify [show 1 ≤ d by omega]; nlinarith
      have hsplit : m * (d - 1) + m = m * d := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right m (by omega))
      omega
  exact ⟨hmul, hm1, hmn1, by omega⟩

private lemma prod_Icc_one_eq_fin {M : Type*} [CommMonoid M] (d : ℕ) (f : ℕ → M) :
    ∏ j ∈ Finset.Icc 1 (d - 1), f j = ∏ i : Fin (d - 1), f (i.1 + 1) :=
  Finset.prod_bij (fun j hj ↦ ⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂
      have hv := congrArg Fin.val h; dsimp at hv; omega)
    (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos i.1, i.2⟩, Fin.ext (by simp)⟩)
    (fun j hj ↦ congrArg f (by have := Finset.mem_Icc.mp hj; dsimp; omega))

private lemma sum_Icc_one_eq_fin {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 (d - 1), f j = ∑ i : Fin (d - 1), f (i.1 + 1) :=
  Finset.sum_bij (fun j hj ↦ ⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂
      have hv := congrArg Fin.val h; dsimp at hv; omega)
    (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos i.1, i.2⟩, Fin.ext (by simp)⟩)
    (fun j hj ↦ congrArg f (by have := Finset.mem_Icc.mp hj; dsimp; omega))

private lemma sum_sub_two_symm {s : Finset ℕ} {c : ℕ}
    (hs : ∀ j ∈ s, c - j ∈ s ∧ j ≤ c) :
    ∑ j ∈ s, ((c : ℤ) - 2 * (j : ℤ)) = 0 := by
  have hrev : ∑ j ∈ s, ((c : ℤ) - 2 * (j : ℤ)) =
      ∑ j ∈ s, ((c : ℤ) - 2 * ((c - j : ℕ) : ℤ)) :=
    Finset.sum_bij (fun j _ ↦ c - j) (fun j hj ↦ (hs j hj).1)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by have := (hs j₁ hj₁).2; have := (hs j₂ hj₂).2; omega)
      (fun j hj ↦ ⟨c - j, (hs j hj).1, by have := (hs j hj).2; omega⟩)
      (fun j hj ↦ by have := (hs j hj).2; congr 2; omega)
  have hdouble : 2 * ∑ j ∈ s, ((c : ℤ) - 2 * (j : ℤ)) = 0 := by
    calc 2 * ∑ j ∈ s, ((c : ℤ) - 2 * (j : ℤ))
        = (∑ j ∈ s, ((c : ℤ) - 2 * (j : ℤ))) +
            ∑ j ∈ s, ((c : ℤ) - 2 * ((c - j : ℕ) : ℤ)) := by
          conv_lhs => rw [two_mul]; arg 2; rw [hrev]
      _ = ∑ j ∈ s, (((c : ℤ) - 2 * (j : ℤ)) + ((c : ℤ) - 2 * ((c - j : ℕ) : ℤ))) :=
          (Finset.sum_add_distrib).symm
      _ = 0 := Finset.sum_eq_zero fun j hj ↦ by
          have := (hs j hj).2
          rw [show ((c - j : ℕ) : ℤ) = (c : ℤ) - (j : ℤ) by omega]; ring
  omega

private lemma symm_sum_d_sub_two {d r : ℕ} (hd : 0 < d) {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.range d) (hS_card : S.card = r + 1)
    (hS_symm : ∀ j ∈ Finset.range d, j ∈ S ↔ d - 1 - j ∈ S) :
    ∑ j ∈ S, ((d : ℤ) - 2 * (j : ℤ)) = (r + 1 : ℤ) := by
  have h0 : ∑ j ∈ S, (((d - 1 : ℕ) : ℤ) - 2 * (j : ℤ)) = 0 :=
    sum_sub_two_symm fun j hj ↦
      have hjr := Finset.mem_range.mp (hS_sub hj)
      ⟨(hS_symm j (hS_sub hj)).mp hj, by omega⟩
  have heq : ∑ j ∈ S, ((d : ℤ) - 2 * (j : ℤ)) =
      ∑ j ∈ S, ((((d - 1 : ℕ) : ℤ) - 2 * (j : ℤ)) + 1) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [show ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 by omega]; ring
  rw [heq, Finset.sum_add_distrib, h0, zero_add, Finset.sum_const, nsmul_eq_mul, hS_card]
  push_cast; ring

private lemma choose_two_add_self (m : ℕ) :
    ((m.choose 2 : ℕ) : ℤ) + (m : ℤ) = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
  have h2 := two_mul_div_two_nat m; have h1 := two_mul_pred_div_two_nat m
  rw [← Nat.choose_two_right] at h1; linarith

private lemma choose_two_sub_pred {m : ℕ} (hm : 1 ≤ m) :
    ((m.choose 2 : ℕ) : ℤ) - (((m - 1).choose 2 : ℕ) : ℤ) = (m : ℤ) - 1 := by
  have h1 := two_mul_pred_div_two_nat m; have h2 := two_mul_pred_div_two_nat (m - 1)
  rw [← Nat.choose_two_right] at h1 h2
  rw [show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega] at h2; linarith

private lemma filter_Icc_mem_symm {d : ℕ} {S : Finset ℕ} (hS_sub : S ⊆ Finset.range d) :
    (Finset.Icc 1 (d - 1)).filter (fun j ↦ j ∈ S) = S.erase 0 := by
  ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase]
  refine ⟨fun h ↦ ⟨by omega, h.2⟩, fun h ↦ ?_⟩
  have hjd := Finset.mem_range.mp (hS_sub h.2); exact ⟨⟨by omega, by omega⟩, h.2⟩

private lemma km_exponent_sum {d r n m : ℕ} (hdr : r < d) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hmul : n + r = m * d) {S : Finset ℕ} (hS_sub : S ⊆ Finset.range d)
    (hS_card : S.card = r + 1) (hS_symm : ∀ j ∈ Finset.range d, j ∈ S ↔ d - 1 - j ∈ S) :
    (if 0 ∈ S then (d : ℤ) * ((n - m : ℕ) : ℤ) else 0) +
        ∑ j ∈ Finset.Icc 1 (d - 1),
          (((d : ℤ) - ((d : ℤ) - 2 * (j : ℤ)) * (n : ℤ)) *
              ((if j ∈ S then m - 1 else m : ℕ) : ℤ) +
            (d : ℤ) * (((if j ∈ S then m - 1 else m : ℕ).choose 2 : ℕ) : ℤ)) =
      expA d n r - r := by
  have hd0 : 0 < d := by omega
  have hnr : (n : ℤ) + (r : ℤ) = (m : ℤ) * (d : ℤ) := by exact_mod_cast hmul
  let baseTerm : ℕ → ℤ := fun j ↦
    ((d : ℤ) - ((d : ℤ) - 2 * (j : ℤ)) * (n : ℤ)) * (m : ℤ) +
      (d : ℤ) * ((m.choose 2 : ℕ) : ℤ)
  let shiftTerm : ℕ → ℤ := fun j ↦ ((n : ℤ) + (r : ℤ)) - ((d : ℤ) - 2 * (j : ℤ)) * (n : ℤ)
  have hterm : ∀ j : ℕ,
      (((d : ℤ) - ((d : ℤ) - 2 * (j : ℤ)) * (n : ℤ)) *
          ((if j ∈ S then m - 1 else m : ℕ) : ℤ) +
        (d : ℤ) * (((if j ∈ S then m - 1 else m : ℕ).choose 2 : ℕ) : ℤ)) =
      baseTerm j - if j ∈ S then shiftTerm j else 0 := fun j ↦ by
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte, baseTerm, shiftTerm]
      rw [show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega]
      linear_combination -(d : ℤ) * choose_two_sub_pred hm + hnr
    · simp [hj, baseTerm]
  have hIcc_sum : ∑ j ∈ Finset.Icc 1 (d - 1), ((d : ℤ) - 2 * (j : ℤ)) = 0 :=
    sum_sub_two_symm fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega
  have hbase_sum : ∑ j ∈ Finset.Icc 1 (d - 1), baseTerm j =
      (d : ℤ) * ((d : ℤ) - 1) * ((m * (m + 1) / 2 : ℕ) : ℤ) := by
    have hexp : ∀ j : ℕ, baseTerm j = (d : ℤ) * (((m.choose 2 : ℕ) : ℤ) + (m : ℤ)) -
        ((n : ℤ) * (m : ℤ)) * ((d : ℤ) - 2 * (j : ℤ)) := fun j ↦ by dsimp [baseTerm]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hIcc_sum, mul_zero, sub_zero,
      Finset.sum_const, Nat.card_Icc, show d - 1 + 1 - 1 = d - 1 by omega,
      nsmul_eq_mul, choose_two_add_self, show ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 by omega]
    ring
  have hshift_sum : ∑ j ∈ Finset.Icc 1 (d - 1), (if j ∈ S then shiftTerm j else 0) =
      ∑ j ∈ S.erase 0, shiftTerm j := by rw [← Finset.sum_filter, filter_Icc_mem_symm hS_sub]
  have hsh : ∑ j ∈ S.erase 0, shiftTerm j = ((S.erase 0).card : ℤ) * ((n : ℤ) + (r : ℤ)) -
      (∑ j ∈ S.erase 0, ((d : ℤ) - 2 * (j : ℤ))) * (n : ℤ) := by
    dsimp only [shiftTerm]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul]
  have hS_d2 := symm_sum_d_sub_two hd0 hS_sub hS_card hS_symm
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_sub_distrib, hbase_sum, hshift_sum,
    hsh, expA_eq_of_add_eq_mul hd0 hmul]
  by_cases h0 : 0 ∈ S
  · have hN : (d : ℤ) * ((n - m : ℕ) : ℤ) = (d : ℤ) * (n : ℤ) - ((n : ℤ) + (r : ℤ)) := by
      rw [show ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) by omega]; linarith [hnr]
    have hcard_erase : (S.erase 0).card = r := by rw [Finset.card_erase_of_mem h0, hS_card]; omega
    have hsum_d2 : ∑ j ∈ S.erase 0, ((d : ℤ) - 2 * (j : ℤ)) = (r : ℤ) + 1 - (d : ℤ) := by
      have hadd := Finset.add_sum_erase S (fun j ↦ (d : ℤ) - 2 * (j : ℤ)) h0
      simp only [Nat.cast_zero, mul_zero, sub_zero] at hadd; linarith
    simp only [h0, ↓reduceIte, hN, hcard_erase, hsum_d2]; ring
  · rw [Finset.erase_eq_of_notMem h0]
    simp only [h0, ↓reduceIte, zero_add, hS_card, hS_d2]; push_cast; ring

private lemma km_sum_nVec_eq {d r n m : ℕ} (hdr : r < d) (hm : 1 ≤ m) (hmul : n + r = m * d)
    (hmn1 : m ≤ n - 1) (hn : 1 < n) {S : Finset ℕ} (hS_sub : S ⊆ Finset.range d)
    (hS_card : S.card = r + 1) :
    ∑ i : Fin (d - 1), (if i.1 + 1 ∈ S then m - 1 else m) =
      if 0 ∈ S then n - m else n - 1 - m := by
  have hS_inter := filter_Icc_mem_symm hS_sub
  have hsub : S.erase 0 ⊆ Finset.Icc 1 (d - 1) := by
    rw [← hS_inter]; exact Finset.filter_subset _ _
  have hcard : ((Finset.Icc 1 (d - 1)).filter (fun j ↦ j ∉ S)).card =
      (d - 1) - (S.erase 0).card := by
    rw [Finset.filter_not, hS_inter, Finset.card_sdiff_of_subset hsub, Nat.card_Icc]; omega
  rw [← sum_Icc_one_eq_fin d (fun j ↦ if j ∈ S then m - 1 else m), Finset.sum_ite,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hS_inter, hcard]
  have hnr : (n : ℤ) + (r : ℤ) = (m : ℤ) * (d : ℤ) := by exact_mod_cast hmul
  have hd1 : 1 ≤ d := by omega
  by_cases h0 : 0 ∈ S
  · have hc : (S.erase 0).card = r := by rw [Finset.card_erase_of_mem h0, hS_card]; omega
    simp only [h0, ↓reduceIte, hc]; zify [hm, show r ≤ d - 1 by omega, show m ≤ n by omega, hd1]
    linarith [hnr]
  · have hc : (S.erase 0).card = r + 1 := by rw [Finset.erase_eq_of_notMem h0, hS_card]
    have hle : r + 1 ≤ d - 1 := by
      have hcard_le := Finset.card_le_card (show S ⊆ Finset.Icc 1 (d - 1) from fun j hj ↦
        Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hj),
          by have := Finset.mem_range.mp (hS_sub hj); omega⟩)
      rw [Nat.card_Icc, hS_card] at hcard_le; omega
    simp only [h0, ↓reduceIte, hc]; zify [hm, hle, hmn1, show 1 ≤ n by omega, hd1]; linarith [hnr]

private lemma km_neg_q_exp_eq {d r n m : ℕ} (hdr : r < d) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hmul : n + r = m * d) {S : Finset ℕ} (hS_sub : S ⊆ Finset.range d)
    (hS_card : S.card = r + 1) (hS_symm : ∀ j ∈ Finset.range d, j ∈ S ↔ d - 1 - j ∈ S) :
    let q : RatFunc ℚ := RatFunc.X; let Q := q ^ (d : ℤ)
    let N := if 0 ∈ S then n - m else n - 1 - m
    let b : Fin (d - 1) → RatFunc ℚ := fun i ↦
      q ^ ((d : ℤ) - ((d : ℤ) - 2 * ((i.1 + 1 : ℕ) : ℤ)) * (n : ℤ))
    let nVec : Fin (d - 1) → ℕ := fun i ↦ if i.1 + 1 ∈ S then m - 1 else m
    (∏ i : Fin (d - 1), b i ^ nVec i) * Q ^ (∑ i : Fin (d - 1), (nVec i).choose 2) *
        (if 0 ∈ S then Q ^ N else 1) = q ^ (expA d n r - r) := by
  intro q Q N b nVec
  have hq0 : q ≠ 0 := RatFunc.X_ne_zero
  have hb_zp : ∀ i : Fin (d - 1), b i ^ nVec i =
      q ^ (((d : ℤ) - ((d : ℤ) - 2 * ((i.1 + 1 : ℕ) : ℤ)) * (n : ℤ)) * (nVec i : ℤ)) :=
    fun i ↦ by simp only [b, ← zpow_natCast _ (nVec i), ← zpow_mul]
  have hprod_zpow : (∏ i : Fin (d - 1), b i ^ nVec i) = q ^ (∑ i : Fin (d - 1),
      ((d : ℤ) - ((d : ℤ) - 2 * ((i.1 + 1 : ℕ) : ℤ)) * (n : ℤ)) * (nVec i : ℤ)) := by
    simp_rw [hb_zp]
    induction (Finset.univ : Finset (Fin (d - 1))) using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ hq0]
  have hQ_zpow : Q ^ (∑ i : Fin (d - 1), (nVec i).choose 2) =
      q ^ (∑ i : Fin (d - 1), (d : ℤ) * ((nVec i).choose 2 : ℤ)) := by
    simp only [Q, ← zpow_natCast (q ^ (d : ℤ)), ← zpow_mul]
    congr 1; push_cast; rw [Finset.mul_sum]
  have hif_zpow : (if 0 ∈ S then Q ^ N else (1 : RatFunc ℚ)) =
      q ^ (if 0 ∈ S then (d : ℤ) * ((n - m : ℕ) : ℤ) else 0) := by
    split_ifs with h0
    · simp only [Q, N, h0, ↓reduceIte, ← zpow_natCast (q ^ (d : ℤ)), ← zpow_mul]
    · simp
  rw [hprod_zpow, hQ_zpow, hif_zpow, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
  congr 1
  rw [← Finset.sum_add_distrib, ← sum_Icc_one_eq_fin d (fun j ↦
    ((d : ℤ) - ((d : ℤ) - 2 * (j : ℤ)) * (n : ℤ)) * ((if j ∈ S then m - 1 else m : ℕ) : ℤ) +
      (d : ℤ) * (((if j ∈ S then m - 1 else m : ℕ).choose 2 : ℕ) : ℤ)),
    add_comm, km_exponent_sum hdr hm hmn hmul hS_sub hS_card hS_symm]

private lemma km_neg_b_shift {d r n m : ℕ} (hm1 : 1 ≤ m) (hmul : n + r = m * d) (S : Finset ℕ)
    (j : ℕ) :
    let q : RatFunc ℚ := RatFunc.X; let a := q ^ (-(n : ℤ)); let Q := q ^ (d : ℤ)
    q ^ ((d : ℤ) - ((d : ℤ) - 2 * (j : ℤ)) * (n : ℤ)) * Q ^ (if j ∈ S then m - 1 else m) =
      a ^ ((d : ℤ) - 1 - 2 * (j : ℤ)) * q ^ (if j ∈ S then (r : ℤ) else (d + r : ℤ)) := by
  intro q a Q
  have hq0 : q ≠ 0 := RatFunc.X_ne_zero
  have hnr : (n : ℤ) + (r : ℤ) = (m : ℤ) * (d : ℤ) := by exact_mod_cast hmul
  dsimp only [Q, a]
  rw [← zpow_natCast (q ^ (d : ℤ)), ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
  congr 1
  by_cases hj : j ∈ S
  · have hdm : (d : ℤ) * ((m - 1 : ℕ) : ℤ) = (n : ℤ) + (r : ℤ) - (d : ℤ) := by
      rw [Nat.cast_sub hm1, Nat.cast_one]; linarith [hnr]
    simp only [hj, ↓reduceIte, hdm]; ring
  · simp only [hj, ↓reduceIte]; linear_combination -hnr

private lemma km_neg_j0_eq {d r n m : ℕ} (hmul : n + r = m * d) (hmn1 : m ≤ n - 1)
    (hn : 1 ≤ n) (S : Finset ℕ) :
    let q : RatFunc ℚ := RatFunc.X; let a := q ^ (-(n : ℤ)); let Q := q ^ (d : ℤ)
    let N := if 0 ∈ S then n - m else n - 1 - m
    a ^ ((d : ℤ) - 1 - 2 * (0 : ℤ)) * q ^ (if 0 ∈ S then (r : ℤ) else (d + r : ℤ)) =
      (Q ^ N)⁻¹ := by
  intro q a Q N
  have hq0 : q ≠ 0 := RatFunc.X_ne_zero
  have hnr : (n : ℤ) + (r : ℤ) = (m : ℤ) * (d : ℤ) := by exact_mod_cast hmul
  dsimp only [a, Q]
  rw [← zpow_natCast (q ^ (d : ℤ)) N, ← zpow_mul, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hq0]
  congr 1
  by_cases h0 : 0 ∈ S
  · have hN : ((N : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := by
      dsimp only [N]; simp only [h0, ↓reduceIte]; omega
    simp only [h0, ↓reduceIte, hN]; linarith [hnr]
  · have hN : ((N : ℕ) : ℤ) = (n : ℤ) - 1 - (m : ℤ) := by
      dsimp only [N]; simp only [h0, ↓reduceIte]; omega
    simp only [h0, ↓reduceIte, hN]; linarith [hnr]

private lemma symmLHS_trunc_neg {d r n m : ℕ} (hd0 : 0 < d) (hm1 : 1 ≤ m) (hmul : n + r = m * d)
    (hmn1 : m ≤ n - 1) (hn : 1 < n) (S : Finset ℕ) :
    let q : RatFunc ℚ := RatFunc.X; let a := q ^ (-(n : ℤ)); let Q := q ^ (d : ℤ)
    let N := if 0 ∈ S then n - m else n - 1 - m
    let b : Fin (d - 1) → RatFunc ℚ := fun i ↦
      q ^ ((d : ℤ) - ((d : ℤ) - 2 * ((i.1 + 1 : ℕ) : ℤ)) * (n : ℤ))
    let nVec : Fin (d - 1) → ℕ := fun i ↦ if i.1 + 1 ∈ S then m - 1 else m
    symmLHS q a d r n S =
      ∑ k ∈ Finset.range (N + 1), TauCeti.qPochhammer ((Q ^ N)⁻¹) Q k *
          (∏ i : Fin (d - 1), TauCeti.qPochhammer (b i * Q ^ nVec i) Q k) /
          (TauCeti.qPochhammer Q Q k * ∏ i : Fin (d - 1), TauCeti.qPochhammer (b i) Q k) *
          Q ^ k := by
  intro q a Q N b nVec
  have hq0 : q ≠ 0 := RatFunc.X_ne_zero; have hQ0 : Q ≠ 0 := zpow_ne_zero _ hq0
  have hN1 : N + 1 ≤ n := by dsimp only [N]; split_ifs <;> omega
  have hb_eq : ∀ j : ℕ, a ^ ((d : ℤ) - 2 * (j : ℤ)) * Q =
      q ^ ((d : ℤ) - ((d : ℤ) - 2 * (j : ℤ)) * (n : ℤ)) := fun j ↦ by
    simp only [a, Q, ← zpow_mul, ← zpow_add₀ hq0]; congr 1; ring
  have hj0 := km_neg_j0_eq hmul hmn1 (by omega) S
  rw [symmLHS_def, ← Finset.sum_subset (Finset.range_mono hN1)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [symmTerm_def]
    have hsplit_num : (∏ j ∈ Finset.range d, TauCeti.qPochhammer
          (a ^ ((d : ℤ) - 1 - 2 * (j : ℤ)) *
            q ^ (if j ∈ S then (r : ℤ) else (d + r : ℤ))) Q k) =
        TauCeti.qPochhammer ((Q ^ N)⁻¹) Q k *
          ∏ i : Fin (d - 1), TauCeti.qPochhammer (b i * Q ^ nVec i) Q k := by
      have hrng : Finset.range d = Finset.range ((d - 1) + 1) := congrArg Finset.range (by omega)
      rw [hrng, Finset.prod_range_succ', Nat.cast_zero, hj0, mul_comm,
        ← Fin.prod_univ_eq_prod_range _ (d - 1)]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ (congrArg (fun x ↦
        TauCeti.qPochhammer x Q k) (km_neg_b_shift hm1 hmul S (i.1 + 1))).symm
    have hsplit_den : (∏ j ∈ Finset.Icc 1 (d - 1),
          TauCeti.qPochhammer (a ^ ((d : ℤ) - 2 * (j : ℤ)) * Q) Q k) =
        ∏ i : Fin (d - 1), TauCeti.qPochhammer (b i) Q k := by
      rw [prod_Icc_one_eq_fin d]; exact Finset.prod_congr rfl fun i _ ↦ by rw [hb_eq]
    rw [hsplit_num, hsplit_den]; ring
  · intro k hk hkn
    simp only [Finset.mem_range, not_lt] at hk hkn; rw [symmTerm_def]
    have hzero : TauCeti.qPochhammer (a ^ ((d : ℤ) - 1 - 2 * ((0 : ℕ) : ℤ)) *
        q ^ (if (0 : ℕ) ∈ S then (r : ℤ) else (d + r : ℤ))) Q k = 0 := by
      rw [Nat.cast_zero, hj0, TauCeti.qPochhammer_eq_zero_iff]
      exact ⟨N, hkn, inv_mul_cancel₀ (pow_ne_zero N hQ0)⟩
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hd0) hzero, zero_mul, zero_div]

private lemma symm_denom_ratio_neg {d r n m : ℕ} (hm1 : 1 ≤ m) (hmn1 : m ≤ n - 1)
    (hmul : n + r = m * d) (hcop_n : d.Coprime n) {S : Finset ℕ} (hS_sub : S ⊆ Finset.range d) :
    let q : RatFunc ℚ := RatFunc.X; let a := q ^ (-(n : ℤ)); let Q := q ^ (d : ℤ)
    let b : Fin (d - 1) → RatFunc ℚ := fun i ↦
      q ^ ((d : ℤ) - ((d : ℤ) - 2 * ((i.1 + 1 : ℕ) : ℤ)) * (n : ℤ))
    let nVec : Fin (d - 1) → ℕ := fun i ↦ if i.1 + 1 ∈ S then m - 1 else m
    (∏ i : Fin (d - 1), TauCeti.qPochhammer (b i) Q m) /
        (∏ i : Fin (d - 1), TauCeti.qPochhammer (b i) Q (nVec i)) =
      ∏ j ∈ S.erase 0, (1 - a ^ ((d : ℤ) - 1 - 2 * (j : ℤ)) * q ^ (r : ℤ)) := by
  intro q a Q b nVec
  rw [← Finset.prod_div_distrib, ← prod_Icc_one_eq_fin d (fun j ↦
    TauCeti.qPochhammer (q ^ ((d : ℤ) - ((d : ℤ) - 2 * (j : ℤ)) * (n : ℤ))) Q m /
      TauCeti.qPochhammer (q ^ ((d : ℤ) - ((d : ℤ) - 2 * (j : ℤ)) * (n : ℤ))) Q
        (if j ∈ S then m - 1 else m))]
  have hterm_div : ∀ j ∈ Finset.Icc 1 (d - 1),
      TauCeti.qPochhammer (q ^ ((d : ℤ) - ((d : ℤ) - 2 * (j : ℤ)) * (n : ℤ))) Q m /
        TauCeti.qPochhammer (q ^ ((d : ℤ) - ((d : ℤ) - 2 * (j : ℤ)) * (n : ℤ))) Q
          (if j ∈ S then m - 1 else m) =
        if j ∈ S then (1 - a ^ ((d : ℤ) - 1 - 2 * (j : ℤ)) * q ^ (r : ℤ)) else 1 := by
    intro j _
    have hne0 := km_denom_ne_zero hcop_n (by omega : m - 1 ≤ n - 1) ((d : ℤ) - 2 * (j : ℤ))
    have hnem := km_denom_ne_zero hcop_n hmn1 ((d : ℤ) - 2 * (j : ℤ))
    by_cases hjs : j ∈ S
    · have hnum : TauCeti.qPochhammer (q ^ ((d : ℤ) - ((d : ℤ) - 2 * (j : ℤ)) * (n : ℤ))) Q m =
          TauCeti.qPochhammer (q ^ ((d : ℤ) - ((d : ℤ) - 2 * (j : ℤ)) * (n : ℤ))) Q (m - 1) *
            (1 - q ^ ((d : ℤ) - ((d : ℤ) - 2 * (j : ℤ)) * (n : ℤ)) * Q ^ (m - 1)) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, TauCeti.qPochhammer_succ]
      have hs := km_neg_b_shift hm1 hmul S j
      simp only [hjs, ↓reduceIte] at hs ⊢; rw [hnum, mul_div_cancel_left₀ _ hne0, hs]
    · simp only [hjs, ↓reduceIte]; exact div_self hnem
  rw [Finset.prod_congr rfl hterm_div, ← Finset.prod_filter, filter_Icc_mem_symm hS_sub]

private lemma symm_km_alg_mem {K : Type*} [Field K] {N M : ℕ} (hNM : N = M + 1)
    {Q QN1 Ppow Qch F0 PdenKM PdenM qExp : K} (hkm : PdenKM ≠ 0) (hm : PdenM ≠ 0)
    (hQ : Q ≠ 0) (hF0 : 1 - (Q ^ N)⁻¹ = F0) (hqe : Ppow * Qch * Q ^ N = qExp) :
    (-1 : K) ^ N * (QN1 * (1 - Q ^ N) * Ppow) / PdenKM * Qch =
      F0 * (PdenM / PdenKM) * QN1 * qExp / ((-1 : K) ^ M * PdenM) := by
  have hsign : (-1 : K) ^ M * (-1 : K) ^ M = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hfac : 1 - Q ^ N = -Q ^ N * F0 := by rw [← hF0]; field_simp [pow_ne_zero N hQ]; ring
  have hrhs : F0 * (PdenM / PdenKM) * QN1 * qExp / ((-1 : K) ^ M * PdenM) =
      F0 * QN1 * qExp / ((-1 : K) ^ M * PdenKM) := by
    field_simp [hkm, hm, pow_ne_zero M (by norm_num : (-1 : K) ≠ 0)]
  rw [hfac, hNM, pow_succ, hrhs, ← hqe, div_mul_eq_mul_div,
    div_eq_div_iff hkm (mul_ne_zero (pow_ne_zero M (by norm_num)) hkm)]
  calc (-1 : K) ^ M * (-1) * (QN1 * (-Q ^ (M + 1) * F0) * Ppow) * Qch * ((-1 : K) ^ M * PdenKM)
      = ((-1 : K) ^ M * (-1 : K) ^ M) * (F0 * QN1 * (Ppow * Qch * Q ^ (M + 1)) * PdenKM) := by
        ring
    _ = _ := by rw [hsign, one_mul, hNM]

private lemma symm_km_alg_notMem {K : Type*} [Field K] {N : ℕ}
    {QN Ppow Qch PdenKM PdenM qExp : K} (hkm : PdenKM ≠ 0) (hm : PdenM ≠ 0)
    (hqe : Ppow * Qch = qExp) :
    (-1 : K) ^ N * (QN * Ppow) / PdenKM * Qch =
      (PdenM / PdenKM) * QN * qExp / ((-1 : K) ^ N * PdenM) := by
  have hsign : (-1 : K) ^ N * (-1 : K) ^ N = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hrhs : (PdenM / PdenKM) * QN * qExp / ((-1 : K) ^ N * PdenM) =
      QN * qExp / ((-1 : K) ^ N * PdenKM) := by
    field_simp [hkm, hm, pow_ne_zero N (by norm_num : (-1 : K) ≠ 0)]
  rw [hrhs, ← hqe, div_mul_eq_mul_div,
    div_eq_div_iff hkm (mul_ne_zero (pow_ne_zero N (by norm_num)) hkm)]
  calc (-1 : K) ^ N * (QN * Ppow) * Qch * ((-1 : K) ^ N * PdenKM)
      = ((-1 : K) ^ N * (-1 : K) ^ N) * (QN * (Ppow * Qch) * PdenKM) := by ring
    _ = _ := by rw [hsign, one_mul]

private lemma symmLHS_eq_symmRHS_neg {d r n : ℕ} (hr : 1 ≤ r) (hdr : r < d)
    (hcop : d.Coprime r) (hn : 1 < n) (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d])
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.range d) (hS_card : S.card = r + 1)
    (hS_symm : ∀ j ∈ Finset.range d, j ∈ S ↔ d - 1 - j ∈ S) :
    symmLHS (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) d r n S =
      symmRHS (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) d r n S := by
  let q : RatFunc ℚ := RatFunc.X; let a := q ^ (-(n : ℤ)); let Q := q ^ (d : ℤ)
  have hq0 : q ≠ 0 := RatFunc.X_ne_zero; have hQ0 : Q ≠ 0 := zpow_ne_zero _ hq0
  have hd0 : 0 < d := by omega
  obtain ⟨hmul, hm1, hmn1, _⟩ := modeq_nat_mul hr hdr hn hmod
  let m := (n + r) / d; have hmn : m ≤ n := by omega
  have hcop_n : d.Coprime n := coprime_add_eq_mul_right hcop hmul
  let N : ℕ := if 0 ∈ S then n - m else n - 1 - m
  let b : Fin (d - 1) → RatFunc ℚ := fun i ↦
    q ^ ((d : ℤ) - ((d : ℤ) - 2 * ((i.1 + 1 : ℕ) : ℤ)) * (n : ℤ))
  let nVec : Fin (d - 1) → ℕ := fun i ↦ if i.1 + 1 ∈ S then m - 1 else m
  have hb_eq : ∀ j : ℕ, a ^ ((d : ℤ) - 2 * (j : ℤ)) * Q =
      q ^ ((d : ℤ) - ((d : ℤ) - 2 * (j : ℤ)) * (n : ℤ)) := fun j ↦ by
    simp only [a, Q, ← zpow_mul, ← zpow_add₀ hq0]; congr 1; ring
  have hLHS_trunc : symmLHS q a d r n S =
      ∑ k ∈ Finset.range (N + 1), TauCeti.qPochhammer ((Q ^ N)⁻¹) Q k *
          (∏ i : Fin (d - 1), TauCeti.qPochhammer (b i * Q ^ nVec i) Q k) /
          (TauCeti.qPochhammer Q Q k * ∏ i : Fin (d - 1), TauCeti.qPochhammer (b i) Q k) *
          Q ^ k := symmLHS_trunc_neg hd0 hm1 hmul hmn1 hn S
  have hsum_nVec : ∑ i : Fin (d - 1), nVec i = N :=
    km_sum_nVec_eq hdr hm1 hmul hmn1 hn hS_sub hS_card
  have hKM := QCalculus.karlssonMinton_sum hQ0 b nVec hsum_nVec (km_q_denom_ne_zero hd0 N)
    fun i ↦ km_denom_ne_zero hcop_n (show N ≤ n - 1 by dsimp only [N]; split_ifs <;> omega)
      ((d : ℤ) - 2 * ((i.1 + 1 : ℕ) : ℤ))
  have hPden_eq : (∏ i : Fin (d - 1), TauCeti.qPochhammer (b i) Q m) /
        (∏ i : Fin (d - 1), TauCeti.qPochhammer (b i) Q (nVec i)) =
      ∏ j ∈ S.erase 0, (1 - a ^ ((d : ℤ) - 1 - 2 * (j : ℤ)) * q ^ (r : ℤ)) :=
    symm_denom_ratio_neg hm1 hmn1 hmul hcop_n hS_sub
  have hq_exp_eq : (∏ i : Fin (d - 1), b i ^ nVec i) *
        Q ^ (∑ i : Fin (d - 1), (nVec i).choose 2) *
      (if 0 ∈ S then Q ^ N else 1) = q ^ (expA d n r - r) :=
    km_neg_q_exp_eq hdr hm1 hmn hmul hS_sub hS_card hS_symm
  have hb_den_prod : (∏ j ∈ Finset.Icc 1 (d - 1),
        TauCeti.qPochhammer (a ^ ((d : ℤ) - 2 * (j : ℤ)) * Q) Q m) =
      ∏ i : Fin (d - 1), TauCeti.qPochhammer (b i) Q m := by
    rw [prod_Icc_one_eq_fin d]; exact Finset.prod_congr rfl fun i _ ↦ by rw [hb_eq]
  have hkm_den_ne : (∏ i : Fin (d - 1), TauCeti.qPochhammer (b i) Q (nVec i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      km_denom_ne_zero hcop_n (by dsimp only [nVec]; split_ifs <;> omega) _
  have hm_den_ne : (∏ i : Fin (d - 1), TauCeti.qPochhammer (b i) Q m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ km_denom_ne_zero hcop_n hmn1 _
  rw [hLHS_trunc, hKM, symmRHS_def, hb_den_prod]
  by_cases h0 : 0 ∈ S
  · have hNs : N = (n - 1 - m) + 1 := by dsimp only [N]; simp only [h0, ↓reduceIte]; omega
    have hj0_fac : 1 - (Q ^ N)⁻¹ = 1 - a ^ ((d : ℤ) - 1 - 2 * (0 : ℤ)) * q ^ (r : ℤ) := by
      have hj : a ^ ((d : ℤ) - 1 - 2 * (0 : ℤ)) * q ^ (if 0 ∈ S then (r : ℤ) else (d + r : ℤ)) =
          (Q ^ N)⁻¹ := km_neg_j0_eq hmul hmn1 (by omega) S
      simp only [h0, ↓reduceIte] at hj; rw [← hj]
    have hS_prod : (∏ j ∈ S, (1 - a ^ ((d : ℤ) - 1 - 2 * (j : ℤ)) * q ^ (r : ℤ))) =
        (1 - a ^ ((d : ℤ) - 1 - 2 * (0 : ℤ)) * q ^ (r : ℤ)) *
          ((∏ i : Fin (d - 1), TauCeti.qPochhammer (b i) Q m) /
            ∏ i : Fin (d - 1), TauCeti.qPochhammer (b i) Q (nVec i)) := by
      rw [← Finset.mul_prod_erase S _ h0, Nat.cast_zero, hPden_eq]
    have hQ_succ : TauCeti.qPochhammer Q Q N =
        TauCeti.qPochhammer Q Q (n - 1 - m) * (1 - Q ^ N) := by
      conv_lhs => rw [hNs, TauCeti.qPochhammer_succ]
      rw [← pow_succ', ← hNs]
    simp only [h0, ↓reduceIte] at hq_exp_eq
    rw [hQ_succ, hS_prod]
    exact symm_km_alg_mem hNs hkm_den_ne hm_den_ne hQ0 hj0_fac hq_exp_eq
  · have hN_eq : N = n - 1 - m := by dsimp only [N]; simp only [h0, ↓reduceIte]
    rw [Finset.erase_eq_of_notMem h0] at hPden_eq
    simp only [h0, ↓reduceIte, mul_one] at hq_exp_eq
    rw [← hPden_eq, ← hN_eq]
    exact symm_km_alg_notMem hkm_den_ne hm_den_ne hq_exp_eq

/-- Parametric root vanishing of `symmLHS - symmRHS` at $a = q^n$ and $a = q^{-n}$. -/
theorem eval_qPow_of_symmSet {d r n : ℕ} (hr : 1 ≤ r) (hdr : r < d) (hcop : d.Coprime r)
    (hn : 1 < n) (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.range d) (hS_card : S.card = r + 1)
    (hS_symm : ∀ j ∈ Finset.range d, j ∈ S ↔ d - 1 - j ∈ S) :
    symmLHS (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) d r n S =
        symmRHS (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) d r n S ∧
      symmLHS (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) d r n S =
        symmRHS (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) d r n S := by
  have hneg := symmLHS_eq_symmRHS_neg hr hdr hcop hn hmod hS_sub hS_card hS_symm
  have hpos : symmLHS (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) d r n S =
      symmRHS (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) d r n S := by
    rw [← symmLHS_inv _ _ d r n hS_symm, ← symmRHS_inv _ _ d r n hS_sub hS_symm, ← zpow_neg]
    exact hneg
  exact ⟨hpos, hneg⟩

end SymmSetKM

end Papers.arxiv_2304_00960
