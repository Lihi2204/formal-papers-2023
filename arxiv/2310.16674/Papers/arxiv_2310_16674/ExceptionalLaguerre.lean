module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Connecting exceptional
   orthogonal polynomials of different kind", arXiv:2310.16674,
   https://arxiv.org/abs/2310.16674, DOI: https://doi.org/10.1063/5.0186779. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.MonicClassical

/-!
# Type I, II, and III $X_m$-Laguerre Polynomials (`arxiv-2310.16674`)

Formalizes Section II.2 definitions of type I, II, and III $X_m$-Laguerre exceptional orthogonal
polynomials (`\label{eq:l1}`--`\label{eq:l3-bis}`) over any characteristic-zero field `K`,
together with monicity, degree, Miki--Tsujimoto differential-operator representation, and the
Liaw--Littlejohn--Milson--Stewart conversion for types I and II.

## Main declarations

* `Papers.arxiv_2310_16674.xLaguerreI`, `xLaguerreI_def`, `xLaguerreI_zero`,
  `monic_xLaguerreI`, `natDegree_xLaguerreI`, `xLaguerreI_eq_miki_operator`
* `Papers.arxiv_2310_16674.xLaguerreII`, `xLaguerreII_def`, `monic_xLaguerreII`,
  `natDegree_xLaguerreII`, `xLaguerreII_pole_sharpness`
* `Papers.arxiv_2310_16674.xLaguerreIII`, `xLaguerreIII_def`, `xLaguerreIII_zero`,
  `xLaguerreIII_of_ge`, `xLaguerreIII_of_missing`
* `Papers.arxiv_2310_16674.liawLaguerreI`, `liawLaguerreI_def`, `liawLaguerreI_eq_xLaguerreI`,
  `liawLaguerreII`, `liawLaguerreII_def`

## Source correspondence

* `main.tex`, Section II.2 (`\label{eq:l1}`--`\label{eq:l3-bis}`, lines 124--210).

## Formalization Notes

* `xLaguerreII_pole_sharpness` witnesses the `α + n - m = 0` pole documented in
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Papers.arxiv_2310_16674

/-! ### Section 3: $X_m$-Laguerre Polynomials -/

section XLaguerre

variable (K : Type*) [Field K] [CharZero K]

/-- Type-I $X_m$-Laguerre polynomial `\widehat{L}_n^{(\mathrm{I}, m)}(X; α)`, monic of degree
`n + m` for all `m, n : ℕ`:
`(-1)^m (\widehat{L}_m^{(α+1)}(-X)\widehat{L}_n^{(α)}(X)`
`- n \widehat{L}_m^{(α)}(-X)\widehat{L}_{n-1}^{(α+1)}(X))`. -/
noncomputable def xLaguerreI (α : K) (m n : ℕ) : K[X] :=
  C ((-1 : K) ^ m) *
    ((monicLaguerre K (α + 1) m).comp (-X) * monicLaguerre K α n -
      C (n : K) * (monicLaguerre K α m).comp (-X) * monicLaguerre K (α + 1) (n - 1))

/-- Definitional expansion of `xLaguerreI`. -/
theorem xLaguerreI_def (α : K) (m n : ℕ) :
    xLaguerreI K α m n =
      C ((-1 : K) ^ m) *
        ((monicLaguerre K (α + 1) m).comp (-X) * monicLaguerre K α n -
          C (n : K) * (monicLaguerre K α m).comp (-X) * monicLaguerre K (α + 1) (n - 1)) :=
  rfl

/-- At `n = 0`, `xLaguerreI K α m 0 = C ((-1 : K) ^ m) * (monicLaguerre K (α + 1) m).comp (-X)`. -/
@[simp, grind =]
theorem xLaguerreI_zero (α : K) (m : ℕ) :
    xLaguerreI K α m 0 = C ((-1 : K) ^ m) * (monicLaguerre K (α + 1) m).comp (-X) := by
  simp [xLaguerreI_def]

/-- Type-II $X_m$-Laguerre polynomial `\widehat{L}_n^{(\mathrm{II}, m)}(X; α)`, monic of degree
`n + m` whenever `α + n - m ≠ 0`:
`(α + n - m)⁻¹ (n X \widehat{L}_m^{(-α)}(X)\widehat{L}_{n-1}^{(α+1)}(X)`
`- (m - α) \widehat{L}_m^{(-α-1)}(X)\widehat{L}_n^{(α)}(X))`. -/
noncomputable def xLaguerreII (α : K) (m n : ℕ) : K[X] :=
  C ((α + (n : K) - (m : K))⁻¹) *
    (C (n : K) * X * monicLaguerre K (-α) m * monicLaguerre K (α + 1) (n - 1) -
      C ((m : K) - α) * monicLaguerre K (-α - 1) m * monicLaguerre K α n)

/-- Definitional expansion of `xLaguerreII`. -/
theorem xLaguerreII_def (α : K) (m n : ℕ) :
    xLaguerreII K α m n =
      C ((α + (n : K) - (m : K))⁻¹) *
        (C (n : K) * X * monicLaguerre K (-α) m * monicLaguerre K (α + 1) (n - 1) -
          C ((m : K) - α) * monicLaguerre K (-α - 1) m * monicLaguerre K α n) :=
  rfl

/-- Type-III $X_m$-Laguerre polynomial `\widehat{L}_n^{(\mathrm{III}, m)}(X; α)`, equal to `1` for
`n = 0`, `0` on the `m` missing degrees `1 ≤ n ≤ m`, and
`(-1)^m (\widehat{L}_m^{(-α)}(-X)\widehat{L}_{n-m}^{(α-1)}(X)`
`- m X \widehat{L}_{m-1}^{(-α+1)}(-X)\widehat{L}_{n-m-1}^{(α)}(X))` for `n ≥ m + 1`. -/
noncomputable def xLaguerreIII (α : K) (m n : ℕ) : K[X] :=
  if n = 0 then 1
  else if m + 1 ≤ n then
    C ((-1 : K) ^ m) *
      ((monicLaguerre K (-α) m).comp (-X) * monicLaguerre K (α - 1) (n - m) -
        C (m : K) * X * (monicLaguerre K (-α + 1) (m - 1)).comp (-X) *
          monicLaguerre K α (n - m - 1))
  else 0

/-- Definitional expansion of `xLaguerreIII`. -/
theorem xLaguerreIII_def (α : K) (m n : ℕ) :
    xLaguerreIII K α m n =
      if n = 0 then 1
      else if m + 1 ≤ n then
        C ((-1 : K) ^ m) *
          ((monicLaguerre K (-α) m).comp (-X) * monicLaguerre K (α - 1) (n - m) -
            C (m : K) * X * (monicLaguerre K (-α + 1) (m - 1)).comp (-X) *
              monicLaguerre K α (n - m - 1))
      else 0 :=
  rfl

/-- At `n = 0`, `xLaguerreIII K α m 0 = 1`. -/
@[simp, grind =]
theorem xLaguerreIII_zero (α : K) (m : ℕ) : xLaguerreIII K α m 0 = 1 := by
  simp [xLaguerreIII_def]

/-- Branch expansion of `xLaguerreIII` for `m + 1 ≤ n`. -/
theorem xLaguerreIII_of_ge (α : K) {m n : ℕ} (h : m + 1 ≤ n) :
    xLaguerreIII K α m n =
      C ((-1 : K) ^ m) *
        ((monicLaguerre K (-α) m).comp (-X) * monicLaguerre K (α - 1) (n - m) -
          C (m : K) * X * (monicLaguerre K (-α + 1) (m - 1)).comp (-X) *
            monicLaguerre K α (n - m - 1)) := by
  have hn0 : n ≠ 0 := by omega
  simp [xLaguerreIII_def, hn0, h]

/-- Vanishing of `xLaguerreIII` on the `m` missing degrees `1 ≤ n ≤ m`. -/
theorem xLaguerreIII_of_missing (α : K) {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n ≤ m) :
    xLaguerreIII K α m n = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hnot : ¬ m + 1 ≤ n := by omega
  simp [xLaguerreIII_def, hn0, hnot]

private lemma leadingCoeff_monicLaguerre_comp_neg_X (α : K) (m : ℕ) :
    ((monicLaguerre K α m).comp (-X)).natDegree = m ∧
      ((monicLaguerre K α m).comp (-X)).leadingCoeff = (-1 : K) ^ m := by
  have hnd : ((monicLaguerre K α m).comp (-X)).natDegree = m := by
    rw [natDegree_comp, natDegree_monicLaguerre, natDegree_neg, natDegree_X, mul_one]
  have hlc : ((monicLaguerre K α m).comp (-X)).leadingCoeff = (-1 : K) ^ m := by
    rw [comp_neg_X_leadingCoeff_eq, natDegree_monicLaguerre,
      (monic_monicLaguerre K α m).leadingCoeff, mul_one]
  exact ⟨hnd, hlc⟩

private lemma xLaguerreI_degree_aux (α : K) (m n : ℕ) :
    let A : K[X] := (monicLaguerre K (α + 1) m).comp (-X) * monicLaguerre K α n
    let B : K[X] := C (n : K) * (monicLaguerre K α m).comp (-X) * monicLaguerre K (α + 1) (n - 1)
    A.natDegree = n + m ∧ A.leadingCoeff = (-1 : K) ^ m ∧ (-B).degree < A.degree := by
  have hm := leadingCoeff_monicLaguerre_comp_neg_X K (α + 1) m
  have hm1 := leadingCoeff_monicLaguerre_comp_neg_X K α m
  let A : K[X] := (monicLaguerre K (α + 1) m).comp (-X) * monicLaguerre K α n
  let B : K[X] := C (n : K) * (monicLaguerre K α m).comp (-X) * monicLaguerre K (α + 1) (n - 1)
  have hcomp_ne : (monicLaguerre K (α + 1) m).comp (-X) ≠ 0 := by
    rw [Ne, comp_neg_X_eq_zero_iff]; exact monicLaguerre_ne_zero K (α + 1) m
  have hA_ne : A ≠ 0 := mul_ne_zero hcomp_ne (monicLaguerre_ne_zero K α n)
  have hA_nd : A.natDegree = n + m := by
    dsimp [A]
    rw [natDegree_mul hcomp_ne (monicLaguerre_ne_zero K α n), hm.1, natDegree_monicLaguerre]
    omega
  have hA_deg : A.degree = ((n + m : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hA_ne, hA_nd]
  have hA_lc : A.leadingCoeff = (-1 : K) ^ m := by
    dsimp [A]
    rw [leadingCoeff_mul, hm.2, (monic_monicLaguerre K α n).leadingCoeff, mul_one]
  have hB_deg : (-B).degree < A.degree := by
    rw [degree_neg, hA_deg]
    dsimp [B]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, map_zero, zero_mul, degree_zero]
      exact WithBot.bot_lt_coe (0 + m)
    · have hd1 : ((monicLaguerre K α m).comp (-X)).degree ≤ (m : WithBot ℕ) := by
        calc ((monicLaguerre K α m).comp (-X)).degree
            ≤ (((monicLaguerre K α m).comp (-X)).natDegree : WithBot ℕ) := degree_le_natDegree
          _ = (m : WithBot ℕ) := by rw [hm1.1]
      have h1 : (C (n : K) * (monicLaguerre K α m).comp (-X)).degree ≤ (m : WithBot ℕ) := by
        simpa only [zero_add] using degree_mul_le_of_le (degree_C_le (a := (n : K))) hd1
      have hdeg_le : (C (n : K) * (monicLaguerre K α m).comp (-X) *
          monicLaguerre K (α + 1) (n - 1)).degree ≤ ((m + (n - 1) : ℕ) : WithBot ℕ) := by
        refine (degree_mul_le _ _).trans ?_
        rw [degree_monicLaguerre]
        push_cast
        exact add_le_add h1 le_rfl
      refine lt_of_le_of_lt hdeg_le ?_
      exact_mod_cast (by omega : m + (n - 1) < n + m)
  exact ⟨hA_nd, hA_lc, hB_deg⟩

/-- `xLaguerreI K α m n` is unconditionally monic of degree `n + m`. -/
theorem monic_xLaguerreI (α : K) (m n : ℕ) :
    (xLaguerreI K α m n).Monic := by
  rw [xLaguerreI_def]
  have haux := xLaguerreI_degree_aux K α m n
  let A : K[X] := (monicLaguerre K (α + 1) m).comp (-X) * monicLaguerre K α n
  let B : K[X] := C (n : K) * (monicLaguerre K α m).comp (-X) * monicLaguerre K (α + 1) (n - 1)
  have hsub_lc : (A - B).leadingCoeff = (-1 : K) ^ m := by
    rw [sub_eq_add_neg, add_comm, leadingCoeff_add_of_degree_lt haux.2.2, haux.2.1]
  rw [Monic, leadingCoeff_mul, leadingCoeff_C, show (A - B) =
    (monicLaguerre K (α + 1) m).comp (-X) * monicLaguerre K α n -
      C (n : K) * (monicLaguerre K α m).comp (-X) * monicLaguerre K (α + 1) (n - 1) from rfl,
    hsub_lc, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- `(xLaguerreI K α m n).natDegree = n + m`. -/
theorem natDegree_xLaguerreI (α : K) (m n : ℕ) :
    (xLaguerreI K α m n).natDegree = n + m := by
  rw [xLaguerreI_def]
  have haux := xLaguerreI_degree_aux K α m n
  let A : K[X] := (monicLaguerre K (α + 1) m).comp (-X) * monicLaguerre K α n
  let B : K[X] := C (n : K) * (monicLaguerre K α m).comp (-X) * monicLaguerre K (α + 1) (n - 1)
  have hA_ne : A ≠ 0 := fun h ↦ by
    have hlc := haux.2.1
    change A.leadingCoeff = (-1 : K) ^ m at hlc
    rw [h, leadingCoeff_zero] at hlc
    exact pow_ne_zero m (by norm_num : (-1 : K) ≠ 0) hlc.symm
  have hA_deg : A.degree = ((n + m : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hA_ne, haux.1]
  have hsub_deg : (A - B).degree = ((n + m : ℕ) : WithBot ℕ) := by
    rw [sub_eq_add_neg, add_comm, degree_add_eq_right_of_degree_lt haux.2.2, hA_deg]
  have hpow : (-1 : K) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  rw [natDegree_C_mul hpow]
  exact natDegree_eq_of_degree_eq_some hsub_deg

/-- Miki--Tsujimoto differential-operator representation of `xLaguerreI K α m n`:
`\widehat{L}_n^{(\mathrm{I}, m)}(X; α) = (-1)^{m+1} (L_m^{(α)}(-X) (\partial_X - 1) L_n^{(α)}(X)`
`- (\partial_X L_m^{(α)}(-X)) L_n^{(α)}(X))`. -/
theorem xLaguerreI_eq_miki_operator (α : K) (m n : ℕ) :
    xLaguerreI K α m n =
      C ((-1 : K) ^ (m + 1)) *
        ((monicLaguerre K α m).comp (-X) *
            (derivative (monicLaguerre K α n) - monicLaguerre K α n) -
          derivative ((monicLaguerre K α m).comp (-X)) * monicLaguerre K α n) := by
  have hL_sub : derivative (monicLaguerre K α n) - monicLaguerre K α n =
      -monicLaguerre K (α + 1) n := by
    have hA4 := monicLaguerre_sub_one_eq_add K (α + 1) n
    rw [add_sub_cancel_right] at hA4
    rw [derivative_monicLaguerre, hA4]
    ring
  have hL_m_sub : ((monicLaguerre K (α + 1) m).comp (-X)) =
      (monicLaguerre K α m).comp (-X) -
        C (m : K) * (monicLaguerre K (α + 1) (m - 1)).comp (-X) := by
    have hA4 := congrArg (·.comp (-X)) (monicLaguerre_sub_one_eq_add K (α + 1) m)
    rw [add_sub_cancel_right, add_comp, mul_comp, C_comp] at hA4
    linear_combination -hA4
  have hderiv_m : derivative ((monicLaguerre K α m).comp (-X)) =
      -C (m : K) * (monicLaguerre K (α + 1) (m - 1)).comp (-X) := by
    rw [derivative_comp, derivative_neg, derivative_X, derivative_monicLaguerre, mul_comp, C_comp]
    ring
  have hM_sub : (monicLaguerre K α m).comp (-X) * (-monicLaguerre K (α + 1) n) -
      derivative ((monicLaguerre K α m).comp (-X)) * monicLaguerre K α n =
      -((monicLaguerre K (α + 1) m).comp (-X) * monicLaguerre K α n -
        C (n : K) * (monicLaguerre K α m).comp (-X) * monicLaguerre K (α + 1) (n - 1)) := by
    have hA4n := monicLaguerre_sub_one_eq_add K (α + 1) n
    rw [add_sub_cancel_right] at hA4n
    rw [hderiv_m, hL_m_sub]
    linear_combination (monicLaguerre K α m).comp (-X) * hA4n
  rw [hL_sub, hM_sub, xLaguerreI_def, pow_succ]
  rw [map_mul, map_neg, map_one]
  ring

private lemma xLaguerreII_num_degree_coeff (α : K) (m n : ℕ) :
    let P : K[X] := C (n : K) * X * monicLaguerre K (-α) m * monicLaguerre K (α + 1) (n - 1)
    let Q : K[X] := C ((m : K) - α) * monicLaguerre K (-α - 1) m * monicLaguerre K α n
    (P - Q).degree ≤ ((n + m : ℕ) : WithBot ℕ) ∧
      (P - Q).coeff (n + m) = α + (n : K) - (m : K) := by
  let P : K[X] := C (n : K) * X * monicLaguerre K (-α) m * monicLaguerre K (α + 1) (n - 1)
  let Q : K[X] := C ((m : K) - α) * monicLaguerre K (-α - 1) m * monicLaguerre K α n
  have hQ_nd : (monicLaguerre K (-α - 1) m * monicLaguerre K α n).natDegree = n + m := by
    rw [natDegree_mul (monicLaguerre_ne_zero K (-α - 1) m) (monicLaguerre_ne_zero K α n),
      natDegree_monicLaguerre, natDegree_monicLaguerre]
    omega
  have hQ_mon : (monicLaguerre K (-α - 1) m * monicLaguerre K α n).Monic :=
    (monic_monicLaguerre K (-α - 1) m).mul (monic_monicLaguerre K α n)
  have hQ_deg : Q.degree ≤ ((n + m : ℕ) : WithBot ℕ) := by
    dsimp [Q]
    rw [mul_assoc]
    refine (degree_mul_le _ _).trans ?_
    have hd : (monicLaguerre K (-α - 1) m * monicLaguerre K α n).degree =
        ((n + m : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hQ_mon.ne_zero, hQ_nd]
    rw [hd]
    simpa only [zero_add] using add_le_add (degree_C_le (a := (m : K) - α)) le_rfl
  have hQ_coeff : Q.coeff (n + m) = (m : K) - α := by
    dsimp [Q]
    rw [mul_assoc, coeff_C_mul, ← hQ_nd, hQ_mon.coeff_natDegree, mul_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hP0 : P = 0 := by simp [P]
    refine ⟨?_, ?_⟩
    · change (P - Q).degree ≤ ((0 + m : ℕ) : WithBot ℕ)
      rw [hP0, zero_sub, degree_neg]; exact hQ_deg
    · change (P - Q).coeff (0 + m) = α + ((0 : ℕ) : K) - (m : K)
      rw [hP0, zero_sub, coeff_neg, hQ_coeff, Nat.cast_zero, add_zero, neg_sub]
  · have hX_mon : (X * monicLaguerre K (-α) m * monicLaguerre K (α + 1) (n - 1)).Monic :=
      (monic_X.mul (monic_monicLaguerre K (-α) m)).mul (monic_monicLaguerre K (α + 1) (n - 1))
    have hX_nd : (X * monicLaguerre K (-α) m * monicLaguerre K (α + 1) (n - 1)).natDegree =
        n + m := by
      rw [natDegree_mul (mul_ne_zero X_ne_zero (monicLaguerre_ne_zero K (-α) m))
          (monicLaguerre_ne_zero K (α + 1) (n - 1)),
        natDegree_mul X_ne_zero (monicLaguerre_ne_zero K (-α) m), natDegree_X,
        natDegree_monicLaguerre, natDegree_monicLaguerre]
      omega
    have hP_deg : P.degree ≤ ((n + m : ℕ) : WithBot ℕ) := by
      dsimp [P]
      rw [mul_assoc (C (n : K)), mul_assoc (C (n : K))]
      refine (degree_mul_le _ _).trans ?_
      rw [degree_eq_natDegree hX_mon.ne_zero, hX_nd]
      simpa only [zero_add] using add_le_add (degree_C_le (a := (n : K))) le_rfl
    have hP_coeff : P.coeff (n + m) = (n : K) := by
      dsimp [P]
      rw [mul_assoc (C (n : K)), mul_assoc (C (n : K)), coeff_C_mul, ← hX_nd,
        hX_mon.coeff_natDegree, mul_one]
    refine ⟨(degree_sub_le P Q).trans (max_le hP_deg hQ_deg), ?_⟩
    rw [coeff_sub, hP_coeff, hQ_coeff]; ring

/-- Under `α + n - m ≠ 0`, `xLaguerreII K α m n` is monic of degree `n + m`. -/
theorem monic_xLaguerreII {α : K} {m n : ℕ} (hden : α + (n : K) - (m : K) ≠ 0) :
    (xLaguerreII K α m n).Monic := by
  have haux := xLaguerreII_num_degree_coeff K α m n
  let P : K[X] := C (n : K) * X * monicLaguerre K (-α) m * monicLaguerre K (α + 1) (n - 1)
  let Q : K[X] := C ((m : K) - α) * monicLaguerre K (-α - 1) m * monicLaguerre K α n
  have hcoeff : (P - Q).coeff (n + m) = α + (n : K) - (m : K) := haux.2
  have hnd : (P - Q).natDegree = n + m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_of_degree_le haux.1)
    rw [hcoeff]; exact hden
  have hlc : (P - Q).leadingCoeff = α + (n : K) - (m : K) := by
    rw [leadingCoeff, hnd, hcoeff]
  rw [xLaguerreII_def]
  change (C ((α + (n : K) - (m : K))⁻¹) * (P - Q)).Monic
  rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ hden]

/-- Under `α + n - m ≠ 0`, `(xLaguerreII K α m n).natDegree = n + m`. -/
theorem natDegree_xLaguerreII {α : K} {m n : ℕ} (hden : α + (n : K) - (m : K) ≠ 0) :
    (xLaguerreII K α m n).natDegree = n + m := by
  have haux := xLaguerreII_num_degree_coeff K α m n
  let P : K[X] := C (n : K) * X * monicLaguerre K (-α) m * monicLaguerre K (α + 1) (n - 1)
  let Q : K[X] := C ((m : K) - α) * monicLaguerre K (-α - 1) m * monicLaguerre K α n
  have hnd : (P - Q).natDegree = n + m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_of_degree_le haux.1)
    rw [haux.2]; exact hden
  rw [xLaguerreII_def, natDegree_C_mul (inv_ne_zero hden)]
  exact hnd

/-- Pole sharpness for `xLaguerreII`: when `α = 1, m = 1, n = 0`, `α + n - m = 0`, so
`xLaguerreII K 1 1 0 = 0` is neither monic nor of degree `0 + 1`. -/
theorem xLaguerreII_pole_sharpness :
    (1 : K) + ((0 : ℕ) : K) - ((1 : ℕ) : K) = 0 ∧
      xLaguerreII K 1 1 0 = 0 ∧ ¬ (xLaguerreII K 1 1 0).Monic ∧
        (xLaguerreII K 1 1 0).natDegree ≠ 0 + 1 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · simp [xLaguerreII_def]
  · simp [xLaguerreII_def]
  · simp [xLaguerreII_def]

/-- Liaw--Littlejohn--Milson--Stewart type-I Laguerre exceptional orthogonal polynomial
`L_{m,n}^{\mathrm{I},α}` defined directly in terms of standard generalized Laguerre polynomials
`genLaguerre`: for `m ≤ n`,
`L_{m,n}^{\mathrm{I},α}(X) = L_m^{(α)}(-X) L_{n-m}^{(α-1)}(X) + L_m^{(α-1)}(-X) L_{n-m-1}^{(α)}(X)`
(at `n = m`, `L_m^{(α)}(-X)`). -/
noncomputable def liawLaguerreI (α : K) (m n : ℕ) : K[X] :=
  if n = m then (genLaguerre K α m).comp (-X)
  else if m + 1 ≤ n then
    (genLaguerre K α m).comp (-X) * genLaguerre K (α - 1) (n - m) +
      (genLaguerre K (α - 1) m).comp (-X) * genLaguerre K α (n - m - 1)
  else 0

/-- Definitional expansion of `liawLaguerreI`. -/
theorem liawLaguerreI_def (α : K) (m n : ℕ) :
    liawLaguerreI K α m n =
      if n = m then (genLaguerre K α m).comp (-X)
      else if m + 1 ≤ n then
        (genLaguerre K α m).comp (-X) * genLaguerre K (α - 1) (n - m) +
          (genLaguerre K (α - 1) m).comp (-X) * genLaguerre K α (n - m - 1)
      else 0 :=
  rfl

/-- Normalization conversion between `liawLaguerreI` and `xLaguerreI`: for `m ≤ n`,
`liawLaguerreI K α m n = C ((-1 : K) ^ (n - m) / ((m ! : K) * ((n - m)! : K)))`
`* xLaguerreI K (α - 1) m (n - m)`. -/
theorem liawLaguerreI_eq_xLaguerreI (α : K) {m n : ℕ} (h : m ≤ n) :
    liawLaguerreI K α m n =
      C ((-1 : K) ^ (n - m) / ((m ! : K) * ((n - m)! : K))) *
        xLaguerreI K (α - 1) m (n - m) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [liawLaguerreI_def, ite_eq_left rfl, Nat.sub_self, xLaguerreI_zero,
      genLaguerre_eq_div_factorial_mul_monicLaguerre K α m, mul_comp, C_comp, sub_add_cancel]
    have hpow : (-1 : K) ^ (0 : ℕ) / ((m ! : K) * ((0 : ℕ)! : K)) * (-1 : K) ^ m =
        (-1 : K) ^ m / (m ! : K) := by
      simp [pow_zero, Nat.factorial_zero]; ring
    rw [← mul_assoc, ← map_mul, hpow]
  · have hnm0 : n ≠ m := hlt.ne'
    have hge : m + 1 ≤ n := hlt
    rw [liawLaguerreI_def, ite_eq_right hnm0, ite_eq_left hge, xLaguerreI_def, sub_add_cancel]
    rw [genLaguerre_eq_div_factorial_mul_monicLaguerre K α m,
      genLaguerre_eq_div_factorial_mul_monicLaguerre K (α - 1) (n - m),
      genLaguerre_eq_div_factorial_mul_monicLaguerre K (α - 1) m,
      genLaguerre_eq_div_factorial_mul_monicLaguerre K α (n - m - 1),
      mul_comp, C_comp, mul_comp, C_comp]
    have hm_ne : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hk_ne : ((n - m)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
    have hfac : ((n - m)! : K) = ((n - m : ℕ) : K) * ((n - m - 1)! : K) := by
      have hsub : n - m = (n - m - 1) + 1 := by omega
      nth_rw 1 [hsub]; rw [Nat.factorial_succ, Nat.cast_mul, ← hsub]
    have h1 : ((-1 : K) ^ m / (m ! : K)) * ((-1 : K) ^ (n - m) / ((n - m)! : K)) =
        ((-1 : K) ^ (n - m) / ((m ! : K) * ((n - m)! : K))) * (-1 : K) ^ m := by
      field_simp [hm_ne, hk_ne]
    have h2 : ((-1 : K) ^ m / (m ! : K)) * ((-1 : K) ^ (n - m - 1) / ((n - m - 1)! : K)) =
        ((-1 : K) ^ (n - m) / ((m ! : K) * ((n - m)! : K))) *
          ((-1 : K) ^ m * (-((n - m : ℕ) : K))) := by
      have hsub : n - m = (n - m - 1) + 1 := by omega
      have hp : (-1 : K) ^ (n - m) = (-1 : K) ^ (n - m - 1) * (-1 : K) := by
        nth_rw 1 [hsub]; rw [pow_succ]
      rw [hp, hfac]
      have hk1_ne : ((n - m - 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - m - 1).factorial_ne_zero
      have hnm_ne : ((n - m : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm_ne, hk1_ne, hnm_ne]
    let T1 : K[X] := (monicLaguerre K α m).comp (-X) * monicLaguerre K (α - 1) (n - m)
    let T2 : K[X] := (monicLaguerre K (α - 1) m).comp (-X) * monicLaguerre K α (n - m - 1)
    have hLHS : C ((-1 : K) ^ m / (m ! : K)) * (monicLaguerre K α m).comp (-X) *
          (C ((-1 : K) ^ (n - m) / ((n - m)! : K)) * monicLaguerre K (α - 1) (n - m)) +
        C ((-1 : K) ^ m / (m ! : K)) * (monicLaguerre K (α - 1) m).comp (-X) *
          (C ((-1 : K) ^ (n - m - 1) / ((n - m - 1)! : K)) * monicLaguerre K α (n - m - 1)) =
        C (((-1 : K) ^ m / (m ! : K)) * ((-1 : K) ^ (n - m) / ((n - m)! : K))) * T1 +
        C (((-1 : K) ^ m / (m ! : K)) * ((-1 : K) ^ (n - m - 1) / ((n - m - 1)! : K))) * T2 := by
      dsimp [T1, T2]; simp only [map_mul]; ring
    have hRHS : C ((-1 : K) ^ (n - m) / ((m ! : K) * ((n - m)! : K))) *
        (C ((-1 : K) ^ m) * ((monicLaguerre K α m).comp (-X) * monicLaguerre K (α - 1) (n - m) -
          C ((n - m : ℕ) : K) * (monicLaguerre K (α - 1) m).comp (-X) *
            monicLaguerre K α (n - m - 1))) =
        C (((-1 : K) ^ (n - m) / ((m ! : K) * ((n - m)! : K))) * (-1 : K) ^ m) * T1 +
        C (((-1 : K) ^ (n - m) / ((m ! : K) * ((n - m)! : K))) *
          ((-1 : K) ^ m * (-((n - m : ℕ) : K)))) * T2 := by
      dsimp [T1, T2]; simp only [map_neg, map_mul]; ring
    rw [hLHS, hRHS, h1, h2]

/-- Liaw--Littlejohn--Milson--Stewart type-II Laguerre exceptional orthogonal polynomial
`L_{m,n}^{\mathrm{II},α}` defined directly in terms of standard generalized Laguerre polynomials
`genLaguerre`: for `m ≤ n`,
`L_{m,n}^{\mathrm{II},α}(X) = X L_m^{(-α-1)}(X) L_{n-m-1}^{(α+2)}(X)`
`+ (m - α - 1) L_m^{(-α-2)}(X) L_{n-m}^{(α+1)}(X)` (at `n = m`, `(m - α - 1) L_m^{(-α-2)}(X)`). -/
noncomputable def liawLaguerreII (α : K) (m n : ℕ) : K[X] :=
  if n = m then C ((m : K) - α - 1) * genLaguerre K (-α - 2) m
  else if m + 1 ≤ n then
    X * genLaguerre K (-α - 1) m * genLaguerre K (α + 2) (n - m - 1) +
      C ((m : K) - α - 1) * genLaguerre K (-α - 2) m * genLaguerre K (α + 1) (n - m)
  else 0

/-- Definitional expansion of `liawLaguerreII`. -/
theorem liawLaguerreII_def (α : K) (m n : ℕ) :
    liawLaguerreII K α m n =
      if n = m then C ((m : K) - α - 1) * genLaguerre K (-α - 2) m
      else if m + 1 ≤ n then
        X * genLaguerre K (-α - 1) m * genLaguerre K (α + 2) (n - m - 1) +
          C ((m : K) - α - 1) * genLaguerre K (-α - 2) m * genLaguerre K (α + 1) (n - m)
      else 0 :=
  rfl


end XLaguerre

end Papers.arxiv_2310_16674
