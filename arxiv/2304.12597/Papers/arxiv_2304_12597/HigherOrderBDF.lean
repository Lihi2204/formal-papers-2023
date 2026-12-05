module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Gander, Davide Palitta, "A New
   ParaDiag Time-Parallel Time Integration Method", arXiv:2304.12597,
   https://arxiv.org/abs/2304.12597, DOI: https://doi.org/10.1137/23m1568028. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12597.FourierDFT
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import PaperLib.LinearAlgebra.Matrix.Kronecker

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Higher-Order BDF ParaDiag Formulation, SMW Reduction, and Block Shifted Arnoldi Projection

Section 5 (`Higher-order BDFs`, `arXiv:2304.12597`, `paper_revisionI.tex` L765–1007): Table 1
(`1 ≤ s ≤ 6`), `Σ_s = C_s - E_top α_s E_botᵀ`, DFT `C_s = F⁻¹ Π_s F`, SMW (`J_ℓ^(s)`, `B^(s)`,
`b^(s)`), block shifted Arnoldi, and repaired block projection (`\label{Higher-order BDFs}`,
`\label{tabBDF}`, `\label{eq:discrete_probBDF}`, `\label{eq:linearsystem_s}`,
`\label{eq:def_blockKrylov}`, `\label{eq:blockpolArnoldi}`, `\label{eq:blockshiftedArnoldi}`,
Prop. L954–1007).

## Source correspondence

`paper_revisionI.tex`, Section 5 (`\label{Higher-order BDFs}`).
-/

public section

namespace Papers.arxiv_2304_12597
open scoped BigOperators Matrix Kronecker

/-! ### 1. Table 1 BDF coefficients (`s ∈ {1..6}`) and multistep verification -/

/-- BDF time-step scaling coefficient `β(s)` from Table 1 for `1 ≤ s ≤ 6` (`0` otherwise). -/
noncomputable def bdfTabBeta (s : ℕ) : ℝ := match s with
  | 1 => 1 | 2 => 2 / 3 | 3 => 6 / 11 | 4 => 12 / 25 | 5 => 60 / 137 | 6 => 60 / 147 | _ => 0
theorem bdfTabBeta_def (s : ℕ) : bdfTabBeta s = match s with
  | 1 => 1 | 2 => 2 / 3 | 3 => 6 / 11 | 4 => 12 / 25 | 5 => 60 / 137 | 6 => 60 / 147 | _ => 0 :=
  by rfl
/-- BDF multistep coefficient `α_m(s)` from Table 1 (negated relative to normalized BDF
polynomials so `-U Σ_sᵀ` sits on the left-hand side of `eq:discrete_probBDF`). -/
noncomputable def bdfTabAlpha (s m : ℕ) : ℝ := match s, m with
  | 1, 1 => 1 | 2, 1 => 4 / 3 | 2, 2 => -1 / 3 | 3, 1 => 18 / 11 | 3, 2 => -9 / 11
  | 3, 3 => 2 / 11 | 4, 1 => 48 / 25 | 4, 2 => -36 / 25 | 4, 3 => 16 / 25 | 4, 4 => -3 / 25
  | 5, 1 => 300 / 137 | 5, 2 => -300 / 137 | 5, 3 => 200 / 137 | 5, 4 => -75 / 137
  | 5, 5 => 12 / 137 | 6, 1 => 360 / 147 | 6, 2 => -450 / 147 | 6, 3 => 400 / 147
  | 6, 4 => -225 / 147 | 6, 5 => 72 / 147 | 6, 6 => -10 / 147 | _, _ => 0
theorem bdfTabAlpha_def (s m : ℕ) : bdfTabAlpha s m = match s, m with
  | 1, 1 => 1 | 2, 1 => 4 / 3 | 2, 2 => -1 / 3 | 3, 1 => 18 / 11 | 3, 2 => -9 / 11
  | 3, 3 => 2 / 11 | 4, 1 => 48 / 25 | 4, 2 => -36 / 25 | 4, 3 => 16 / 25 | 4, 4 => -3 / 25
  | 5, 1 => 300 / 137 | 5, 2 => -300 / 137 | 5, 3 => 200 / 137 | 5, 4 => -75 / 137
  | 5, 5 => 12 / 137 | 6, 1 => 360 / 147 | 6, 2 => -450 / 147 | 6, 3 => 400 / 147
  | 6, 4 => -225 / 147 | 6, 5 => 72 / 147 | 6, 6 => -10 / 147 | _, _ => 0 := by rfl
@[simp] theorem bdfTabAlpha_zero (s : ℕ) : bdfTabAlpha s 0 = 0 := by
  rcases s with _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

/-- Exact agreement of Table 1 (`s = 1, 2, 3`) with `LinearMultistep.bdf1`, `bdf2`, `bdf3`. -/
theorem bdfTab_eq_bdf1 : bdfTabBeta 1 = LinearMultistep.bdf1.beta 1 ∧
    ∀ j : Fin 1, bdfTabAlpha 1 (1 - j) = -LinearMultistep.bdf1.alpha j.castSucc := by
  refine ⟨rfl, fun j ↦ ?_⟩; fin_cases j; change (1 : ℝ) = -(-1); norm_num
theorem bdfTab_eq_bdf2 : bdfTabBeta 2 = LinearMultistep.bdf2.beta 2 ∧
    ∀ j : Fin 2, bdfTabAlpha 2 (2 - j) = -LinearMultistep.bdf2.alpha j.castSucc := by
  refine ⟨rfl, fun j ↦ ?_⟩
  fin_cases j <;> [change (-1 / 3 : ℝ) = -(1 / 3); change (4 / 3 : ℝ) = -(-4 / 3)] <;> norm_num
theorem bdfTab_eq_bdf3 : bdfTabBeta 3 = LinearMultistep.bdf3.beta 3 ∧
    ∀ j : Fin 3, bdfTabAlpha 3 (3 - j) = -LinearMultistep.bdf3.alpha j.castSucc := by
  refine ⟨rfl, fun j ↦ ?_⟩; fin_cases j <;> [change (2 / 11 : ℝ) = -(-2 / 11);
    change (-9 / 11 : ℝ) = -(9 / 11); change (18 / 11 : ℝ) = -(-18 / 11)] <;> norm_num

/-- Table 1 coefficients normalize `LinearMultistep.bdfUnnormRho s` for all `1 ≤ s ≤ 6`. -/
theorem bdfTab_bdfUnnormRho_eq {s : ℕ} (hs1 : 1 ≤ s) (hs6 : s ≤ 6) :
    Polynomial.C (bdfTabBeta s) * LinearMultistep.bdfUnnormRho s = Polynomial.X ^ s -
      ∑ m ∈ Finset.Icc 1 s, Polynomial.C (bdfTabAlpha s m) * Polynomial.X ^ (s - m) := by
  have hicc : Finset.Icc 1 s = (Finset.range s).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
  apply Polynomial.funext; intro x; rw [LinearMultistep.bdfUnnormRho_def, hicc, Finset.sum_map,
    Finset.sum_map]; simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_one]
  interval_cases s <;> simp only [Function.Embedding.coeFn_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, bdfTabBeta_def, bdfTabAlpha_def, Nat.reduceSub, Nat.reduceAdd,
    zero_add] <;> ring
/-- Leading coefficient normalization: `bdfTabBeta s * (bdfUnnormRho s).coeff s = 1`. -/
theorem bdfTabBeta_mul_coeff_bdfUnnormRho {s : ℕ} (hs1 : 1 ≤ s) (hs6 : s ≤ 6) :
    bdfTabBeta s * (LinearMultistep.bdfUnnormRho s).coeff s = 1 := by
  have h := congr_arg (·.coeff s) (bdfTab_bdfUnnormRho_eq hs1 hs6)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
    Polynomial.finsetSum_coeff, Finset.sum_eq_zero fun m hm ↦ by simp [Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, show s ≠ s - m by rw [Finset.mem_Icc] at hm; omega]] at h
  linarith
/-- Lower-degree coefficient correspondence with `bdfUnnormRho s` for `1 ≤ s ≤ 6`. -/
theorem bdfTabAlpha_eq_neg_bdfTabBeta_mul_coeff_bdfUnnormRho {s m : ℕ}
    (hs1 : 1 ≤ s) (hs6 : s ≤ 6) (hm1 : 1 ≤ m) (hms : m ≤ s) :
    bdfTabAlpha s m = -bdfTabBeta s * (LinearMultistep.bdfUnnormRho s).coeff (s - m) := by
  have h := congr_arg (·.coeff (s - m)) (bdfTab_bdfUnnormRho_eq hs1 hs6)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr (fun _ ↦ by omega), zero_sub, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single m (fun k hk _ ↦ by simp [Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, show s - m ≠ s - k by rw [Finset.mem_Icc] at hk; omega])
      (fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨hm1, hms⟩) hmem)] at h
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one] at h; linarith

/-! ### 2. BDF Subdiagonal Operator `Σ_s`, Circulant `C_s`, and Rank-`s` Decomposition -/

/-- The `ℓ × ℓ` order-`s` BDF subdiagonal Toeplitz operator `Σ_s`. -/
def bdfSubdiagOp (ℓ s : ℕ) (α : ℕ → ℝ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.lowerToeplitzPoly ℓ s (fun m ↦ if m = 0 then 0 else α m)
theorem bdfSubdiagOp_def (ℓ s : ℕ) (α : ℕ → ℝ) : bdfSubdiagOp ℓ s α =
    Matrix.lowerToeplitzPoly ℓ s (fun m ↦ if m = 0 then 0 else α m) := by rfl
@[simp] theorem bdfSubdiagOp_apply (ℓ s : ℕ) (α : ℕ → ℝ) (i j : Fin ℓ) : bdfSubdiagOp ℓ s α i j =
    if (j : ℕ) < i ∧ (i : ℕ) - j ≤ s then α ((i : ℕ) - j) else 0 := by
  rw [bdfSubdiagOp_def, Matrix.lowerToeplitzPoly_apply]; split_ifs <;> first | omega | rfl
/-- For `s = 1` and `α 1 = 1`, `bdfSubdiagOp` reduces to `Matrix.subdiagShift`. -/
theorem bdfSubdiagOp_one_eq_subdiagShift (ℓ : ℕ) {α : ℕ → ℝ} (h1 : α 1 = 1) :
    bdfSubdiagOp ℓ 1 α = Matrix.subdiagShift ℓ := by
  ext i j; rw [bdfSubdiagOp_apply, Matrix.subdiagShift_apply]
  split_ifs <;> first | omega | (rw [show (i : ℕ) - j = 1 by omega, h1]) | rfl

/-- The `ℓ × ℓ` circulant companion matrix `C_s` wrapping the lower band periodically. -/
def bdfCirculantOp (ℓ s : ℕ) (α : ℕ → ℝ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.twistedCirculantPoly ℓ s (fun m ↦ if m = 0 then 0 else α m) 1
theorem bdfCirculantOp_def (ℓ s : ℕ) (α : ℕ → ℝ) : bdfCirculantOp ℓ s α =
    Matrix.twistedCirculantPoly ℓ s (fun m ↦ if m = 0 then 0 else α m) 1 := by rfl
/-- Entrywise formula for `bdfCirculantOp ℓ s α` when `s < ℓ`. -/
theorem bdfCirculantOp_apply_of_lt {ℓ s : ℕ} (hs : s < ℓ) (α : ℕ → ℝ) (i j : Fin ℓ) :
    bdfCirculantOp ℓ s α i j = if (j : ℕ) < i ∧ (i : ℕ) - j ≤ s then α ((i : ℕ) - j)
      else if (i : ℕ) < j ∧ (i : ℕ) + ℓ - j ≤ s then α ((i : ℕ) + ℓ - j) else 0 := by
  rw [bdfCirculantOp_def, Matrix.twistedCirculantPoly_apply_of_lt hs]
  have := i.isLt; have := j.isLt; split_ifs <;> first | omega | simp

/-- Top `s` coordinate columns `E_top = [e_0, …, e_{s-1}] ∈ ℝ^{ℓ × s}`. -/
def bdfTopEmb (ℓ s : ℕ) : Matrix (Fin ℓ) (Fin s) ℝ :=
  Matrix.of fun (i : Fin ℓ) (j : Fin s) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
theorem bdfTopEmb_def (ℓ s : ℕ) : bdfTopEmb ℓ s =
    Matrix.of fun (i : Fin ℓ) (j : Fin s) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl
@[simp] theorem bdfTopEmb_apply (ℓ s : ℕ) (i : Fin ℓ) (j : Fin s) :
    bdfTopEmb ℓ s i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl
/-- Bottom `s` coordinate columns `E_bot = [e_{ℓ-s}, …, e_{ℓ-1}] ∈ ℝ^{ℓ × s}`. -/
def bdfBotEmb (ℓ s : ℕ) : Matrix (Fin ℓ) (Fin s) ℝ :=
  Matrix.of fun (i : Fin ℓ) (j : Fin s) ↦ if (i : ℕ) + s = ℓ + (j : ℕ) then 1 else 0
theorem bdfBotEmb_def (ℓ s : ℕ) : bdfBotEmb ℓ s =
    Matrix.of fun (i : Fin ℓ) (j : Fin s) ↦ if (i : ℕ) + s = ℓ + (j : ℕ) then 1 else 0 := by rfl
@[simp] theorem bdfBotEmb_apply (ℓ s : ℕ) (i : Fin ℓ) (j : Fin s) :
    bdfBotEmb ℓ s i j = if (i : ℕ) + s = ℓ + (j : ℕ) then 1 else 0 := by rfl
/-- Repaired upper-triangular Toeplitz matrix `α_s ∈ ℝ^{s × s}` with `(i, k)` entry
`α (s + i - k)` for `i ≤ k` and `0` otherwise (fixing the line 834 row-2 `α₁` typo). -/
def bdfAlphaMat (s : ℕ) (α : ℕ → ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun (i k : Fin s) ↦ if (i : ℕ) ≤ (k : ℕ) then α (s + (i : ℕ) - (k : ℕ)) else 0
theorem bdfAlphaMat_def (s : ℕ) (α : ℕ → ℝ) : bdfAlphaMat s α = Matrix.of fun (i k : Fin s) ↦
    if (i : ℕ) ≤ (k : ℕ) then α (s + (i : ℕ) - (k : ℕ)) else 0 := by rfl
@[simp] theorem bdfAlphaMat_apply (s : ℕ) (α : ℕ → ℝ) (i k : Fin s) :
    bdfAlphaMat s α i k = if (i : ℕ) ≤ (k : ℕ) then α (s + (i : ℕ) - (k : ℕ)) else 0 := by rfl
/-- Exact rank-`s` circulant decomposition `Σ_s = C_s - E_top * α_s * E_botᵀ` (`s ≤ ℓ`). -/
theorem bdfSubdiagOp_eq_circulant_sub {ℓ s : ℕ} (hs : s ≤ ℓ) (α : ℕ → ℝ) : bdfSubdiagOp ℓ s α =
    bdfCirculantOp ℓ s α - bdfTopEmb ℓ s * bdfAlphaMat s α * (bdfBotEmb ℓ s)ᵀ := by
  rcases Nat.lt_or_eq_of_le hs with hs_lt | rfl
  · ext i j; rw [Matrix.sub_apply, bdfSubdiagOp_apply, bdfCirculantOp_apply_of_lt hs_lt,
      Matrix.mul_assoc, Matrix.mul_apply]
    by_cases his : (i : ℕ) < s
    · rw [Finset.sum_eq_single ⟨i, his⟩ (fun a _ ha ↦ by simp [bdfTopEmb_apply,
          show (i : ℕ) ≠ a from fun h ↦ ha (Fin.ext h.symm)]) (by simp), bdfTopEmb_apply]
      simp only [↓reduceIte, one_mul, Matrix.mul_apply, Matrix.transpose_apply, bdfBotEmb_apply,
        bdfAlphaMat_apply, mul_ite, mul_one, mul_zero]
      by_cases hj : ℓ ≤ (j : ℕ) + s
      · rw [Finset.sum_eq_single ⟨(j : ℕ) + s - ℓ, by have := j.isLt; omega⟩ (fun k _ hk ↦ by
            simp only [ite_eq_right_iff]; exact fun h _ ↦ absurd (Fin.ext (by dsimp; omega)) hk)
          (by simp)]; have := j.isLt; dsimp
        simp only [eq_true (show (j : ℕ) + s = ℓ + ((j : ℕ) + s - ℓ) by omega), ↓reduceIte]
        by_cases hij : (j : ℕ) < i
        · simp only [hij, show (i : ℕ) - j ≤ s by omega, and_self, ↓reduceIte,
            show ¬((i : ℕ) ≤ (j : ℕ) + s - ℓ) by omega, sub_zero]
        · by_cases hw : (i : ℕ) < j ∧ (i : ℕ) + ℓ - j ≤ s
          · simp only [hij, false_and, ↓reduceIte, hw.1, hw.2, and_self,
              show (i : ℕ) ≤ (j : ℕ) + s - ℓ by omega,
              show s + (i : ℕ) - ((j : ℕ) + s - ℓ) = (i : ℕ) + ℓ - j by omega, sub_self]
          · simp only [hij, false_and, ↓reduceIte, hw, show ¬((i : ℕ) ≤ (j : ℕ) + s - ℓ) by omega,
              sub_zero]
      · rw [Finset.sum_eq_zero fun k _ ↦ by simp [show (j : ℕ) + s ≠ ℓ + (k : ℕ) by omega]]
        have := j.isLt; split_ifs <;> first | omega | ring
    · rw [Finset.sum_eq_zero fun a _ ↦ by have := a.isLt; simp [bdfTopEmb_apply,
        show (i : ℕ) ≠ a by omega]]; split_ifs <;> first | omega | ring
  · ext i j
    have : NeZero s := ⟨i.pos.ne'⟩
    have htop : bdfTopEmb s s = 1 := by
      ext a b; simp [bdfTopEmb_apply, Matrix.one_apply, Fin.ext_iff]
    have hbot : bdfBotEmb s s = 1 := by
      ext a b; simp [bdfBotEmb_apply, Matrix.one_apply, Fin.ext_iff, Nat.add_comm _ s]
    have hC : bdfCirculantOp s s α =
        bdfCirculantOp s (s - 1) α + α s • (1 : Matrix (Fin s) (Fin s) ℝ) := by
      rw [bdfCirculantOp_def, bdfCirculantOp_def, Matrix.twistedCirculantPoly_def,
        Matrix.twistedCirculantPoly_def, Nat.sub_add_cancel (NeZero.pos s), Finset.sum_range_succ,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (NeZero.ne s)),
        Matrix.twistedShift_pow_self (1 : ℝ), one_smul]
    rw [Matrix.sub_apply, htop, hbot, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hC,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      bdfCirculantOp_apply_of_lt (Nat.sub_lt (NeZero.pos s) one_pos), bdfSubdiagOp_apply,
      bdfAlphaMat_apply, Matrix.one_apply]
    have hi := i.isLt; have hj := j.isLt
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
    · have hij_ne : i ≠ j := fun h ↦ hij.ne (congrArg Fin.val h)
      simp only [hij, hij_ne, ↓reduceIte, mul_zero, add_zero, show ¬((j : ℕ) < i) by omega,
        false_and, show (i : ℕ) + s - j ≤ s - 1 by omega, and_self, hij.le,
        show s + (i : ℕ) - j = (i : ℕ) + s - j by omega, sub_self]
    · have hij_eq : i = j := Fin.ext hij
      subst hij_eq
      simp only [lt_irrefl, false_and, ↓reduceIte, mul_one, zero_add, le_refl,
        add_tsub_cancel_right, sub_self]
    · have hij_ne : i ≠ j := fun h ↦ hij.ne' (congrArg Fin.val h)
      simp only [hij, hij_ne, mul_zero, add_zero, show (i : ℕ) - j ≤ s - 1 by omega,
        show (i : ℕ) - j ≤ s by omega, and_self, ↓reduceIte, show ¬((i : ℕ) ≤ (j : ℕ)) by omega,
        sub_zero]

/-! ### 3. DFT Diagonalization and Kronecker SMW Formulation -/

/-- Eigenvalues `π_i^(s) = ∑_{m=1}^s α_m π_i^m` of the order-`s` circulant matrix `C_s`. -/
noncomputable def bdfEig (ℓ s : ℕ) (α : ℕ → ℝ) (i : Fin ℓ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 s, (α m : ℂ) * (paradiagEig ℓ i) ^ m
theorem bdfEig_def (ℓ s : ℕ) (α : ℕ → ℝ) (i : Fin ℓ) :
    bdfEig ℓ s α i = ∑ m ∈ Finset.Icc 1 s, (α m : ℂ) * (paradiagEig ℓ i) ^ m := by rfl
@[simp] theorem bdfEig_zero (ℓ : ℕ) (α : ℕ → ℝ) (i : Fin ℓ) : bdfEig ℓ 0 α i = 0 := by
  simp [bdfEig_def]
/-- For `s = 1`, `bdfEig ℓ 1 α i = α 1 * paradiagEig ℓ i`. -/
theorem bdfEig_one (ℓ : ℕ) (α : ℕ → ℝ) (i : Fin ℓ) :
    bdfEig ℓ 1 α i = (α 1 : ℂ) * paradiagEig ℓ i := by simp [bdfEig_def]
/-- Conjugate symmetry `star (π_i^(s)) = π_{-i}^(s)` for real coefficients. -/
@[simp] theorem star_bdfEig {ℓ : ℕ} [NeZero ℓ] (s : ℕ) (α : ℕ → ℝ) (i : Fin ℓ) :
    star (bdfEig ℓ s α i) = bdfEig ℓ s α (-i) := by
  rw [bdfEig_def, bdfEig_def, Complex.star_def, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, map_pow, Complex.conj_ofReal, ← Complex.star_def, star_paradiagEig]
private lemma sum_range_bdfCoeff_eq_bdfEig (ℓ s : ℕ) (α : ℕ → ℝ) (i : Fin ℓ) :
    ∑ m ∈ Finset.range (s + 1), (((fun k ↦ if k = 0 then 0 else α k) m : ℝ) : ℂ) *
      (paradiagEig ℓ i) ^ m = bdfEig ℓ s α i := by
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos s), show Finset.Ico 1 (s + 1) = Finset.Icc 1 s
    by ext; simp]; simp only [↓reduceIte, Complex.ofReal_zero, zero_mul, zero_add, bdfEig_def]
  exact Finset.sum_congr rfl fun m hm ↦ by simp [show m ≠ 0 by rw [Finset.mem_Icc] at hm; omega]

/-- Spectral diagonalization `F * C_s * F⁻¹ = Π_s = diag(bdfEig ℓ s α)`. -/
theorem fourierMat_mul_bdfCirculantOp_mul_inv {ℓ : ℕ} [NeZero ℓ] (s : ℕ) (α : ℕ → ℝ) :
    fourierMat ℓ * (bdfCirculantOp ℓ s α).map Complex.ofReal * (fourierMat ℓ)⁻¹ =
      Matrix.diagonal (bdfEig ℓ s α) := by
  rw [bdfCirculantOp_def, fourierMat_mul_twistedCirculantPoly_mul_inv]
  congr 1; ext i; exact sum_range_bdfCoeff_eq_bdfEig ℓ s α i
/-- Repaired circulant factorization `C_s = F⁻¹ * Π_s * F` (fixing line 844 `F Π_s F⁻¹`). -/
theorem bdfCirculantOp_eq_inv_fourierMat_mul {ℓ : ℕ} [NeZero ℓ] (s : ℕ) (α : ℕ → ℝ) :
    (bdfCirculantOp ℓ s α).map Complex.ofReal = (fourierMat ℓ)⁻¹ * Matrix.diagonal (bdfEig ℓ s α)
      * fourierMat ℓ := by
  have hdet := (fourierMat ℓ).isUnit_iff_isUnit_det.mp (isUnit_fourierMat ℓ)
  rw [← fourierMat_mul_bdfCirculantOp_mul_inv, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
/-- First-column eigenvalue characterization `F *ᵥ (C_s *ᵥ e₀) = bdfEig ℓ s α`. -/
theorem fourierMat_mulVec_bdfCirculantOp_single_zero {ℓ : ℕ} [NeZero ℓ] (s : ℕ) (α : ℕ → ℝ) :
    fourierMat ℓ *ᵥ ((bdfCirculantOp ℓ s α).map Complex.ofReal *ᵥ Pi.single 0 (1 : ℂ)) =
      bdfEig ℓ s α := by
  rw [bdfCirculantOp_def, fourierMat_mulVec_twistedCirculantPoly_single_zero]
  ext i; exact sum_range_bdfCoeff_eq_bdfEig ℓ s α i

/-- Entries `θ_i^(k) = (F * E_top)_{i,k}` of the left SMW factor `M_s`. -/
noncomputable def bdfTheta (ℓ s : ℕ) (i : Fin ℓ) (k : Fin s) : ℂ :=
  (fourierMat ℓ * (bdfTopEmb ℓ s).map Complex.ofReal) i k
theorem bdfTheta_def (ℓ s : ℕ) (i : Fin ℓ) (k : Fin s) :
    bdfTheta ℓ s i k = (fourierMat ℓ * (bdfTopEmb ℓ s).map Complex.ofReal) i k := by rfl
/-- For `s = 1`, `bdfTheta ℓ 1 i 0 = 1` when `ℓ ≠ 0`. -/
theorem bdfTheta_one {ℓ : ℕ} [NeZero ℓ] (i : Fin ℓ) : bdfTheta ℓ 1 i 0 = 1 := by
  rw [bdfTheta_def, Matrix.mul_apply, Finset.sum_eq_single 0 (fun j _ hj ↦ by
    simp [bdfTopEmb_apply, hj]) (by simp)]; simp [bdfTopEmb_apply, fourierMat_apply]
/-- Entries `γ_i^(k) = (F⁻ᵀ * E_bot * α_sᵀ)_{i,k}` of the right SMW factor `N_s`
(repairing line 867 by transposing `α_s`). -/
noncomputable def bdfGamma (ℓ s : ℕ) (α : ℕ → ℝ) (i : Fin ℓ) (k : Fin s) : ℂ :=
  ((fourierMat ℓ)⁻¹ᵀ * (bdfBotEmb ℓ s * (bdfAlphaMat s α)ᵀ).map Complex.ofReal) i k
theorem bdfGamma_def (ℓ s : ℕ) (α : ℕ → ℝ) (i : Fin ℓ) (k : Fin s) : bdfGamma ℓ s α i k =
    ((fourierMat ℓ)⁻¹ᵀ * (bdfBotEmb ℓ s * (bdfAlphaMat s α)ᵀ).map Complex.ofReal) i k := by rfl
/-- For `s = 1`, `bdfGamma ℓ 1 α i 0 = α 1 * paradiagGamma ℓ i`. -/
theorem bdfGamma_one {ℓ : ℕ} [NeZero ℓ] (α : ℕ → ℝ) (i : Fin ℓ) :
    bdfGamma ℓ 1 α i 0 = (α 1 : ℂ) * paradiagGamma ℓ i := by
  have hlast : (fourierMat ℓ)⁻¹ ⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ i =
      paradiagGamma ℓ i := by
    simpa [Matrix.mulVec_single] using congr_fun (inv_transpose_fourierMat_mulVec_single_last ℓ) i
  rw [bdfGamma_def, Matrix.mul_apply, Finset.sum_eq_single ⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ)
    one_pos⟩ (fun j _ hj ↦ by simp [Matrix.mul_apply, bdfBotEmb_apply,
      show (j : ℕ) + 1 ≠ ℓ from fun h ↦ hj (Fin.ext (by dsimp; omega))]) (by simp)]
  simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_one,
    bdfBotEmb_apply, bdfAlphaMat_apply, Fin.val_zero, le_refl, add_zero, tsub_zero, hlast]
  have := NeZero.pos ℓ; split_ifs <;> first | omega | (rw [one_mul]; ring)

/-- Shifted complex block `(1 - z) • I_n + (τ * β) • K`. -/
noncomputable def bdfBlockOp {n : ℕ} (τ β : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (1 - z) • (1 : Matrix (Fin n) (Fin n) ℂ) + ((τ * β : ℝ) : ℂ) • K.map Complex.ofReal
theorem bdfBlockOp_def {n : ℕ} (τ β : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    bdfBlockOp τ β K z = (1 - z) • 1 + ((τ * β : ℝ) : ℂ) • K.map Complex.ofReal := by rfl
/-- Left SMW factor `M_s = (F * E_top) ⊗ I_n`. -/
noncomputable def bdfM (ℓ s n : ℕ) : Matrix (Fin ℓ × Fin n) (Fin s × Fin n) ℂ :=
  Matrix.of (bdfTheta ℓ s) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
theorem bdfM_def (ℓ s n : ℕ) :
    bdfM ℓ s n = Matrix.of (bdfTheta ℓ s) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by rfl
@[simp] theorem bdfM_apply (ℓ s n : ℕ) (i : Fin ℓ) (a : Fin n) (k : Fin s) (b : Fin n) :
    bdfM ℓ s n (i, a) (k, b) = if a = b then bdfTheta ℓ s i k else 0 := by
  simp [bdfM_def, Matrix.one_apply]
/-- Right SMW factor `N_s = (F⁻ᵀ * E_bot * α_sᵀ) ⊗ I_n` (repaired with `⊗ I_n` and `α_sᵀ`). -/
noncomputable def bdfN (ℓ s n : ℕ) (α : ℕ → ℝ) : Matrix (Fin ℓ × Fin n) (Fin s × Fin n) ℂ :=
  Matrix.of (bdfGamma ℓ s α) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
theorem bdfN_def (ℓ s n : ℕ) (α : ℕ → ℝ) :
    bdfN ℓ s n α = Matrix.of (bdfGamma ℓ s α) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by rfl
@[simp] theorem bdfN_apply (ℓ s n : ℕ) (α : ℕ → ℝ) (i : Fin ℓ) (a : Fin n) (k : Fin s) (b : Fin n) :
    bdfN ℓ s n α (i, a) (k, b) = if a = b then bdfGamma ℓ s α i k else 0 := by
  simp [bdfN_def, Matrix.one_apply]

private lemma transpose_kronecker_one_mul_blockDiagLeft_mul {ℓ s n : ℕ}
    (u v : Matrix (Fin ℓ) (Fin s) ℂ) (B : Fin ℓ → Matrix (Fin n) (Fin n) ℂ)
    (k h : Fin s) (a b : Fin n) : ((u ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᵀ *
      Matrix.blockDiagLeft B * (v ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) (k, a) (h, b) =
      ∑ i : Fin ℓ, (u i k * v i h) * B i a b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
    Matrix.blockDiagLeft_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single b (fun _ _ hc ↦ by simp [hc]) (by simp), Finset.sum_eq_single i
    (fun _ _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj]) (by simp),
    Finset.sum_eq_single a (fun _ _ hc ↦ by simp [hc]) (by simp)]
  simp only [↓reduceIte, mul_one]; ring

section BdfSmw
variable (ℓ s : ℕ) (α : ℕ → ℝ) (τ β : ℝ) {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)

/-- Block-diagonal Kronecker operator `P_s = I_ℓ ⊗ (I_n + τ β K) - Π_s ⊗ I_n`. -/
noncomputable def bdfP : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℂ := (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ)
  ⊗ₖ (1 + ((τ * β : ℝ) : ℂ) • K.map Complex.ofReal) - Matrix.diagonal (bdfEig ℓ s α) ⊗ₖ 1
theorem bdfP_def : bdfP ℓ s α τ β K = (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ (1 + ((τ * β : ℝ) : ℂ) •
    K.map Complex.ofReal) - Matrix.diagonal (bdfEig ℓ s α) ⊗ₖ 1 := by rfl
/-- `bdfP` equals `Matrix.blockDiagLeft (fun i ↦ bdfBlockOp τ β K (bdfEig ℓ s α i))`. -/
theorem bdfP_eq_blockDiagLeft :
    bdfP ℓ s α τ β K = Matrix.blockDiagLeft (fun i ↦ bdfBlockOp τ β K (bdfEig ℓ s α i)) := by
  ext ⟨i, a⟩ ⟨i', a'⟩; simp only [bdfP_def, Matrix.sub_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
    Matrix.blockDiagLeft_apply, bdfBlockOp_def]
  by_cases hi : i = i' <;> by_cases ha : a = a' <;> simp only [hi, ha, ↓reduceIte] <;> ring
/-- Invertibility equivalence for `bdfP`. -/
theorem isUnit_bdfP_iff : IsUnit (bdfP ℓ s α τ β K) ↔
    ∀ i : Fin ℓ, IsUnit (bdfBlockOp τ β K (bdfEig ℓ s α i)) := by
  rw [bdfP_eq_blockDiagLeft]; exact Matrix.isUnit_blockDiagLeft_iff _
/-- Explicit block-diagonal inverse `(bdfP)⁻¹`. -/
theorem inv_bdfP (hP : ∀ i : Fin ℓ, IsUnit (bdfBlockOp τ β K (bdfEig ℓ s α i))) :
    (bdfP ℓ s α τ β K)⁻¹ = Matrix.blockDiagLeft
      (fun i ↦ (bdfBlockOp τ β K (bdfEig ℓ s α i))⁻¹) := by
  rw [bdfP_eq_blockDiagLeft]; exact Matrix.inv_blockDiagLeft hP

/-- Inner SMW capacitance operator `J_ℓ^(s) = I + N_sᵀ P_s⁻¹ M_s ∈ ℂ^{s n × s n}`. -/
noncomputable def bdfInnerOperator : Matrix (Fin s × Fin n) (Fin s × Fin n) ℂ :=
  1 + (bdfN ℓ s n α)ᵀ * (bdfP ℓ s α τ β K)⁻¹ * bdfM ℓ s n
theorem bdfInnerOperator_def : bdfInnerOperator ℓ s α τ β K =
    1 + (bdfN ℓ s n α)ᵀ * (bdfP ℓ s α τ β K)⁻¹ * bdfM ℓ s n := by rfl
/-- Explicit `(k, h)` block formula for `J_ℓ^(s)` (lines 894–907). -/
theorem bdfInnerOperator_block_apply
    (hP : ∀ i : Fin ℓ, IsUnit (bdfBlockOp τ β K (bdfEig ℓ s α i))) (k h : Fin s) (a b : Fin n) :
    bdfInnerOperator ℓ s α τ β K (k, a) (h, b) = (if k = h then (1 : Matrix (Fin n) (Fin n) ℂ) a b
      else 0) + (∑ i : Fin ℓ, (bdfGamma ℓ s α i k * bdfTheta ℓ s i h) •
        (bdfBlockOp τ β K (bdfEig ℓ s α i))⁻¹) a b := by
  rw [bdfInnerOperator_def, Matrix.add_apply, Matrix.one_apply, inv_bdfP ℓ s α τ β K hP,
    bdfN_def, bdfM_def, transpose_kronecker_one_mul_blockDiagLeft_mul]
  congr 1; · by_cases hkh : k = h <;> simp [hkh, Matrix.one_apply]
  · simp [Matrix.sum_apply, Matrix.smul_apply]
end BdfSmw

private lemma map_ofReal_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext _ _; simp [Matrix.mul_apply]
private lemma transpose_fourierMat_mul_transpose_inv (ℓ : ℕ) [NeZero ℓ] :
    (fourierMat ℓ)ᵀ * (fourierMat ℓ)⁻¹ᵀ = 1 := by
  rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _
    ((fourierMat ℓ).isUnit_iff_isUnit_det.mp (isUnit_fourierMat ℓ)), Matrix.transpose_one]
private lemma bdfSubdiagOp_transpose_mul_fourierMat_transpose {ℓ s : ℕ} [NeZero ℓ] (hs : s ≤ ℓ)
    (α : ℕ → ℝ) : ((bdfSubdiagOp ℓ s α).map Complex.ofReal)ᵀ * (fourierMat ℓ)ᵀ =
      (fourierMat ℓ)ᵀ * Matrix.diagonal (bdfEig ℓ s α) -
        (fourierMat ℓ)ᵀ * Matrix.of (bdfGamma ℓ s α) * (Matrix.of (bdfTheta ℓ s))ᵀ := by
  have hdet := (fourierMat ℓ).isUnit_iff_isUnit_det.mp (isUnit_fourierMat ℓ)
  have hC : ((bdfCirculantOp ℓ s α).map Complex.ofReal)ᵀ * (fourierMat ℓ)ᵀ =
      (fourierMat ℓ)ᵀ * Matrix.diagonal (bdfEig ℓ s α) := by
    simpa only [Matrix.transpose_mul, Matrix.diagonal_transpose] using congrArg Matrix.transpose
      (show fourierMat ℓ * (bdfCirculantOp ℓ s α).map Complex.ofReal = Matrix.diagonal
        (bdfEig ℓ s α) * fourierMat ℓ by rw [← fourierMat_mul_bdfCirculantOp_mul_inv]; simp only [
          Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one])
  have hmap : ∀ A B : Matrix (Fin ℓ) (Fin ℓ) ℝ, ((A - B).map Complex.ofReal)ᵀ =
      (A.map Complex.ofReal)ᵀ - (B.map Complex.ofReal)ᵀ := fun _ _ ↦ by ext _ _; simp
  rw [bdfSubdiagOp_eq_circulant_sub hs α, hmap, Matrix.sub_mul, hC]; congr 1
  rw [Matrix.mul_assoc, map_ofReal_mul, Matrix.transpose_mul, map_ofReal_mul,
    Matrix.transpose_mul, Matrix.transpose_map, Matrix.transpose_transpose,
    ← Matrix.transpose_map, ← map_ofReal_mul]
  change _ = (fourierMat ℓ)ᵀ * ((fourierMat ℓ)⁻¹ᵀ * (bdfBotEmb ℓ s *
    (bdfAlphaMat s α)ᵀ).map Complex.ofReal) * (fourierMat ℓ * (bdfTopEmb ℓ s).map Complex.ofReal)ᵀ
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc (fourierMat ℓ)ᵀ,
    transpose_fourierMat_mul_transpose_inv, Matrix.one_mul, Matrix.mul_assoc]

/-- Equivalence of `(I + τ β K) U - U Σ_sᵀ = G` (complex) with
`(P_s + M_s N_sᵀ) *ᵥ Ũ.vec = (G Fᵀ).vec`. -/
theorem bdfDiscreteProbComplex_iff_kronecker {ℓ s : ℕ} [NeZero ℓ] (hs : s ≤ ℓ) (α : ℕ → ℝ)
    (τ β : ℝ) {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin ℓ) ℂ)
    (G : Matrix (Fin n) (Fin ℓ) ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) + ((τ * β : ℝ) : ℂ) • K.map Complex.ofReal) * U - U *
        ((bdfSubdiagOp ℓ s α).map Complex.ofReal)ᵀ = G.map Complex.ofReal ↔ (bdfP ℓ s α τ β K +
        bdfM ℓ s n * (bdfN ℓ s n α)ᵀ) *ᵥ (U * (fourierMat ℓ)ᵀ).vec =
      (G.map Complex.ofReal * (fourierMat ℓ)ᵀ).vec := by
  set Utilde := U * (fourierMat ℓ)ᵀ
  set A := (1 : Matrix (Fin n) (Fin n) ℂ) + ((τ * β : ℝ) : ℂ) • K.map Complex.ofReal
  rw [Matrix.add_mulVec, show bdfP ℓ s α τ β K *ᵥ Utilde.vec = (A * Utilde - Utilde *
      Matrix.diagonal (bdfEig ℓ s α)).vec by rw [bdfP_def, Matrix.sub_mulVec,
      Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec, Matrix.transpose_one,
      Matrix.mul_one, Matrix.one_mul, Matrix.diagonal_transpose, Matrix.vec_sub],
    show (bdfM ℓ s n * (bdfN ℓ s n α)ᵀ) *ᵥ Utilde.vec = (Utilde * Matrix.of (bdfGamma ℓ s α) *
        (Matrix.of (bdfTheta ℓ s))ᵀ).vec by rw [bdfM_def, bdfN_def, Matrix.transpose_kronecker,
      Matrix.transpose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.kronecker_mulVec_vec,
      Matrix.one_mul, Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Utilde,
      Matrix.mul_assoc], ← Matrix.vec_add, ← show (A * U - U * ((bdfSubdiagOp ℓ s α).map
        Complex.ofReal)ᵀ) * (fourierMat ℓ)ᵀ = A * Utilde - Utilde * Matrix.diagonal (bdfEig ℓ s α)
        + Utilde * Matrix.of (bdfGamma ℓ s α) * (Matrix.of (bdfTheta ℓ s))ᵀ by
      rw [Matrix.sub_mul, Matrix.mul_assoc _ U, Matrix.mul_assoc U,
        bdfSubdiagOp_transpose_mul_fourierMat_transpose hs α, Matrix.mul_sub]
      simp only [Utilde, Matrix.mul_assoc]; abel, Matrix.vec_inj]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by simpa only [Matrix.mul_assoc, Matrix.mul_one,
    transpose_fourierMat_mul_transpose_inv] using congrArg (· * (fourierMat ℓ)⁻¹ᵀ) h⟩

/-- Equivalence of the real all-at-once BDF system `(I + τ β K) U - U Σ_sᵀ = G`
(`eq:discrete_probBDF`) with `(P_s + M_s N_sᵀ) *ᵥ Ũ.vec = (G Fᵀ).vec`. -/
theorem bdfDiscreteProb_iff_kronecker {ℓ s : ℕ} [NeZero ℓ] (hs : s ≤ ℓ) (α : ℕ → ℝ) (τ β : ℝ)
    {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (U G : Matrix (Fin n) (Fin ℓ) ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) + (τ * β) • K) * U - U * (bdfSubdiagOp ℓ s α)ᵀ = G ↔
      (bdfP ℓ s α τ β K + bdfM ℓ s n * (bdfN ℓ s n α)ᵀ) *ᵥ (U.map Complex.ofReal *
          (fourierMat ℓ)ᵀ).vec = (G.map Complex.ofReal * (fourierMat ℓ)ᵀ).vec := by
  rw [← Function.Injective.eq_iff (f := fun M : Matrix (Fin n) (Fin ℓ) ℝ ↦ M.map Complex.ofReal)
      (fun _ _ h ↦ Matrix.ext fun i j ↦ Complex.ofReal_injective (congr_fun (congr_fun h i) j)),
    show (((1 : Matrix (Fin n) (Fin n) ℝ) + (τ * β) • K) * U - U *
      (bdfSubdiagOp ℓ s α)ᵀ).map Complex.ofReal = ((1 : Matrix (Fin n) (Fin n) ℂ) + ((τ * β : ℝ)
        : ℂ) • K.map Complex.ofReal) * U.map Complex.ofReal - U.map Complex.ofReal *
      ((bdfSubdiagOp ℓ s α).map Complex.ofReal)ᵀ by ext _ _; simp [Matrix.mul_apply,
        Matrix.one_apply, apply_ite Complex.ofReal]]
  exact bdfDiscreteProbComplex_iff_kronecker hs α τ β K (U.map Complex.ofReal) G

section BdfSmwRhs
variable (ℓ s : ℕ) (α : ℕ → ℝ) (τ β : ℝ) {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
  (G : Matrix (Fin n) (Fin ℓ) ℝ)

/-- Parallel block-diagonal solve `L` with columns `((1 - π_i^(s)) I_n + τ β K)⁻¹ G Fᵀ e_i`. -/
noncomputable def bdfSmwL : Matrix (Fin n) (Fin ℓ) ℂ := Matrix.of fun a i ↦
  ((bdfBlockOp τ β K (bdfEig ℓ s α i))⁻¹ *ᵥ fun b ↦ (G.map Complex.ofReal * (fourierMat ℓ)ᵀ) b i) a
theorem bdfSmwL_def : bdfSmwL ℓ s α τ β K G = Matrix.of fun a i ↦ ((bdfBlockOp τ β K
    (bdfEig ℓ s α i))⁻¹ *ᵥ fun b ↦ (G.map Complex.ofReal * (fourierMat ℓ)ᵀ) b i) a := by rfl
/-- Vectorization `L.vec = P_s⁻¹ *ᵥ (G Fᵀ).vec`. -/
theorem bdfSmwL_vec_eq (hP : ∀ i : Fin ℓ, IsUnit (bdfBlockOp τ β K (bdfEig ℓ s α i))) :
    (bdfSmwL ℓ s α τ β K G).vec = (bdfP ℓ s α τ β K)⁻¹ *ᵥ
      (G.map Complex.ofReal * (fourierMat ℓ)ᵀ).vec := by
  rw [inv_bdfP ℓ s α τ β K hP]; ext ⟨i, a⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i (fun _ _ hi' ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [hi'.symm]) (by simp)]
  simp only [Matrix.blockDiagLeft_apply, ↓reduceIte]; rfl
/-- Matrix right-hand side `B^(s) = L * F⁻ᵀ * E_bot * α_sᵀ ∈ ℂ^{n × s}` (line 853). -/
noncomputable def bdfSmwRhsMat : Matrix (Fin n) (Fin s) ℂ := bdfSmwL ℓ s α τ β K G *
  (fourierMat ℓ)⁻¹ᵀ * (bdfBotEmb ℓ s * (bdfAlphaMat s α)ᵀ).map Complex.ofReal
theorem bdfSmwRhsMat_def : bdfSmwRhsMat ℓ s α τ β K G = bdfSmwL ℓ s α τ β K G *
    (fourierMat ℓ)⁻¹ᵀ * (bdfBotEmb ℓ s * (bdfAlphaMat s α)ᵀ).map Complex.ofReal := by rfl
/-- Vector right-hand side `b^(s) = vec(B^(s))` of `eq:linearsystem_s`. -/
noncomputable def bdfSmwRhsVec : Fin s × Fin n → ℂ := (bdfSmwRhsMat ℓ s α τ β K G).vec
theorem bdfSmwRhsVec_def : bdfSmwRhsVec ℓ s α τ β K G = (bdfSmwRhsMat ℓ s α τ β K G).vec := by rfl
/-- `b^(s) = N_sᵀ *ᵥ P_s⁻¹ *ᵥ (G Fᵀ).vec`. -/
theorem bdfSmwRhsVec_eq (hP : ∀ i : Fin ℓ, IsUnit (bdfBlockOp τ β K (bdfEig ℓ s α i))) :
    bdfSmwRhsVec ℓ s α τ β K G = (bdfN ℓ s n α)ᵀ *ᵥ ((bdfP ℓ s α τ β K)⁻¹ *ᵥ
      (G.map Complex.ofReal * (fourierMat ℓ)ᵀ).vec) := by
  rw [← bdfSmwL_vec_eq ℓ s α τ β K G hP, bdfN_def, Matrix.transpose_kronecker,
    Matrix.transpose_one, Matrix.kronecker_mulVec_vec, Matrix.one_mul, show (Matrix.of (bdfGamma ℓ
      s α))ᵀᵀ = (fourierMat ℓ)⁻¹ᵀ * (bdfBotEmb ℓ s * (bdfAlphaMat s α)ᵀ).map Complex.ofReal from
      Matrix.transpose_transpose _, ← Matrix.mul_assoc, ← bdfSmwRhsMat_def, bdfSmwRhsVec_def]
end BdfSmwRhs

/-- Bidirectional Woodbury invertibility: `P_s + M_s N_sᵀ` is invertible iff `J_ℓ^(s)` is. -/
theorem isUnit_bdfP_add_mul_iff (ℓ s : ℕ) (α : ℕ → ℝ) (τ β : ℝ) {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (hP : ∀ i : Fin ℓ, IsUnit (bdfBlockOp τ β K (bdfEig ℓ s α i))) :
    IsUnit (bdfP ℓ s α τ β K + bdfM ℓ s n * (bdfN ℓ s n α)ᵀ) ↔
      IsUnit (bdfInnerOperator ℓ s α τ β K) := by
  rw [bdfInnerOperator_def]
  exact Matrix.isUnit_add_mul_iff (bdfM ℓ s n) (bdfN ℓ s n α)ᵀ ((isUnit_bdfP_iff ..).mpr hP)

/-- SMW solution theorem: if `x` solves `J_ℓ^(s) *ᵥ x = b^(s)` and `W.vec = P_s⁻¹ M_s x`, then
`U = (L - W) F⁻ᵀ` solves `(I + τ β K) U - U Σ_sᵀ = G`. -/
theorem bdfSmw_solution_of_inner {ℓ s : ℕ} [NeZero ℓ] (hs : s ≤ ℓ) (α : ℕ → ℝ) (τ β : ℝ) {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin ℓ) ℝ)
    (hP : ∀ i : Fin ℓ, IsUnit (bdfBlockOp τ β K (bdfEig ℓ s α i))) (X : Matrix (Fin n) (Fin s) ℂ)
    (hx : bdfInnerOperator ℓ s α τ β K *ᵥ X.vec = bdfSmwRhsVec ℓ s α τ β K G)
    (W : Matrix (Fin n) (Fin ℓ) ℂ) (hW : W.vec = ((bdfP ℓ s α τ β K)⁻¹ * bdfM ℓ s n) *ᵥ X.vec) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) + ((τ * β : ℝ) : ℂ) • K.map Complex.ofReal) *
        ((bdfSmwL ℓ s α τ β K G - W) * (fourierMat ℓ)⁻¹ᵀ) - ((bdfSmwL ℓ s α τ β K G - W) *
        (fourierMat ℓ)⁻¹ᵀ) * ((bdfSubdiagOp ℓ s α).map Complex.ofReal)ᵀ = G.map Complex.ofReal := by
  set P := bdfP ℓ s α τ β K; set M := bdfM ℓ s n
  set N := bdfN ℓ s n α; set L := bdfSmwL ℓ s α τ β K G; set F := fourierMat ℓ
  have hdetF := F.isUnit_iff_isUnit_det.mp (isUnit_fourierMat ℓ)
  have hPdet := P.isUnit_iff_isUnit_det.mp ((isUnit_bdfP_iff ..).mpr hP)
  rw [bdfDiscreteProbComplex_iff_kronecker hs α τ β K, Matrix.mul_assoc, show F⁻¹ᵀ * Fᵀ = 1 by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdetF, Matrix.transpose_one],
    Matrix.mul_one, Matrix.vec_sub, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.add_mulVec,
    show P *ᵥ L.vec = (G.map Complex.ofReal * Fᵀ).vec by rw [bdfSmwL_vec_eq ℓ s α τ β K G hP,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hPdet, Matrix.one_mulVec],
    show P *ᵥ W.vec = M *ᵥ X.vec by rw [hW, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hPdet, Matrix.one_mul], show (M * Nᵀ) *ᵥ L.vec = M *ᵥ
      bdfSmwRhsVec ℓ s α τ β K G by rw [← Matrix.mulVec_mulVec, bdfSmwL_vec_eq ℓ s α τ β K G hP,
      ← bdfSmwRhsVec_eq ℓ s α τ β K G hP], show (M * Nᵀ) *ᵥ W.vec = M *ᵥ ((Nᵀ * P⁻¹ * M) *ᵥ
      X.vec) by simp only [hW, Matrix.mulVec_mulVec, Matrix.mul_assoc]]
  have hdiff : M *ᵥ bdfSmwRhsVec ℓ s α τ β K G - M *ᵥ ((Nᵀ * P⁻¹ * M) *ᵥ X.vec) = M *ᵥ X.vec := by
    rw [← hx, bdfInnerOperator_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]; abel
  linear_combination hdiff

/-! ### 4. Block Krylov Subspaces, Block Arnoldi, and Block Shifted Arnoldi -/

/-- Order-`m` block Krylov subspace `𝒦_m^□(K, B) = span {K^j B e_k | j < m, k < s}`
(`eq:def_blockKrylov`). -/
noncomputable def blockKrylovSubspace {n s : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin s) ℝ) (m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ { v | ∃ j < m, ∃ k : Fin s, v = WithLp.toLp 2 (fun i ↦ ((K ^ j) * B) i k) }
theorem blockKrylovSubspace_def {n s : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin s) ℝ) (m : ℕ) : blockKrylovSubspace K B m = Submodule.span ℝ
      { v | ∃ j < m, ∃ k : Fin s, v = WithLp.toLp 2 (fun i ↦ ((K ^ j) * B) i k) } := by rfl
@[simp] theorem blockKrylovSubspace_zero {n s : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin s) ℝ) : blockKrylovSubspace K B 0 = ⊥ := by
  simp [blockKrylovSubspace_def]

/-- Index equivalence `(j, b) ↦ j * s + b` between `Fin m × Fin s` and `Fin (s * m)`. -/
def blockIndexEquiv (m s : ℕ) : Fin m × Fin s ≃ Fin (s * m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m s))
/-- Block selector matrix `e_j ⊗ I_s ∈ R^{(s * m) × s}` embedding block `j : Fin m`. -/
def blockSelector (R : Type*) [Zero R] [One R] (m s : ℕ) (j : Fin m) :
    Matrix (Fin (s * m)) (Fin s) R := Matrix.of fun (idx : Fin (s * m)) (b : Fin s) ↦
  if (idx : ℕ) = (j : ℕ) * s + (b : ℕ) then 1 else 0
theorem blockSelector_def (R : Type*) [Zero R] [One R] (m s : ℕ) (j : Fin m) :
    blockSelector R m s j = Matrix.of fun (idx : Fin (s * m)) (b : Fin s) ↦
      if (idx : ℕ) = (j : ℕ) * s + (b : ℕ) then 1 else 0 := by rfl
@[simp] theorem blockSelector_apply (R : Type*) [Zero R] [One R] (m s : ℕ) (j : Fin m)
    (idx : Fin (s * m)) (b : Fin s) :
    blockSelector R m s j idx b = if (idx : ℕ) = (j : ℕ) * s + (b : ℕ) then 1 else 0 := by rfl
/-- Kronecker characterization of `blockSelector` via `(Pi.single j 1) ⊗ₖ I_s`. -/
theorem blockSelector_eq_kronecker (R : Type*) [Semiring R] (m s : ℕ) (j : Fin m) :
    blockSelector R m s j = ((Matrix.replicateCol (Fin 1) (Pi.single j (1 : R))) ⊗ₖ
        (1 : Matrix (Fin s) (Fin s) R)).submatrix
      (blockIndexEquiv m s).symm (Equiv.uniqueProd (Fin s) (Fin 1)).symm := by
  ext idx b; simp only [blockSelector_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.replicateCol_apply, Equiv.uniqueProd_symm_apply, Matrix.one_apply, Pi.single_apply]
  have heq : ((idx : ℕ) = (j : ℕ) * s + (b : ℕ)) ↔ (blockIndexEquiv m s).symm idx = (j, b) := by
    rw [(blockIndexEquiv m s).symm_apply_eq, Fin.ext_iff]; simp only [blockIndexEquiv,
      Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv]; dsimp
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [Prod.ext_iff] at heq; by_cases hj : ((blockIndexEquiv m s).symm idx).1 = j <;>
    by_cases hb : ((blockIndexEquiv m s).symm idx).2 = b <;> simp [heq, hj, hb]
@[simp] theorem map_blockSelector {R S : Type*} [Zero R] [One R] [Zero S] [One S] (f : R → S)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (m s : ℕ) (j : Fin m) :
    (blockSelector R m s j).map f = blockSelector S m s j := by
  ext _ _; simp only [Matrix.map_apply, blockSelector_apply]; split_ifs <;> simp [hf0, hf1]
@[simp] theorem blockSelector_transpose_mul_self (R : Type*) [Semiring R] (m s : ℕ) (j : Fin m) :
    (blockSelector R m s j)ᵀ * blockSelector R m s j = 1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ⟨(j : ℕ) * s + (a : ℕ),
    by nlinarith [j.isLt, a.isLt]⟩ (fun _ _ hidx ↦ by rw [Matrix.transpose_apply,
      blockSelector_apply, ite_eq_right_iff.2 fun h ↦ absurd (Fin.ext h) hidx, zero_mul])
    (by simp)]; simp only [Matrix.transpose_apply, blockSelector_apply, ↓reduceIte, one_mul]
  by_cases hab : a = b; · subst hab; simp
  · simp only [hab, ↓reduceIte, ite_eq_right_iff]; exact fun h ↦ absurd (Fin.ext (by omega)) hab

section BlockArnoldi
variable {n s m : ℕ} [NeZero m] {K : Matrix (Fin n) (Fin n) ℝ}
  {V_m : Matrix (Fin n) (Fin (s * m)) ℝ} {T_m : Matrix (Fin (s * m)) (Fin (s * m)) ℝ}
  {V_next : Matrix (Fin n) (Fin s) ℝ} {t_next : Matrix (Fin s) (Fin s) ℝ}

/-- Order-`m` block Arnoldi decomposition (`eq:blockpolArnoldi`, line 928). -/
def IsBlockArnoldiRel (K : Matrix (Fin n) (Fin n) ℝ) (V_m : Matrix (Fin n) (Fin (s * m)) ℝ)
    (T_m : Matrix (Fin (s * m)) (Fin (s * m)) ℝ) (V_next : Matrix (Fin n) (Fin s) ℝ)
    (t_next : Matrix (Fin s) (Fin s) ℝ) : Prop :=
  V_mᵀ * V_m = 1 ∧ V_mᵀ * V_next = 0 ∧ K * V_m = V_m * T_m +
    V_next * t_next * (blockSelector ℝ m s ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩)ᵀ
theorem isBlockArnoldiRel_def : IsBlockArnoldiRel K V_m T_m V_next t_next = (V_mᵀ * V_m = 1 ∧
    V_mᵀ * V_next = 0 ∧ K * V_m = V_m * T_m + V_next * t_next * (blockSelector ℝ m s ⟨m - 1,
      Nat.sub_lt (NeZero.pos m) one_pos⟩)ᵀ) := by rfl
/-- Galerkin projection identity `V_mᵀ K V_m = T_m` from a block Arnoldi relation (line 931). -/
theorem IsBlockArnoldiRel.transpose_mul_mul_eq (hArn : IsBlockArnoldiRel K V_m T_m V_next t_next) :
    V_mᵀ * K * V_m = T_m := by
  rw [Matrix.mul_assoc, hArn.2.2, Matrix.mul_add, ← Matrix.mul_assoc, hArn.1, Matrix.one_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hArn.2.1, Matrix.zero_mul, Matrix.zero_mul, add_zero]
/-- Shift-invariance of the block Arnoldi relation (repaired with `I_{sm}` and factor `τ β`). -/
theorem blockShiftedArnoldi (hArn : IsBlockArnoldiRel K V_m T_m V_next t_next) (τ β : ℝ) (z : ℂ) :
    bdfBlockOp τ β K z * V_m.map Complex.ofReal = V_m.map Complex.ofReal * bdfBlockOp τ β T_m z +
      ((τ * β : ℝ) : ℂ) • (V_next.map Complex.ofReal * t_next.map Complex.ofReal *
        (blockSelector ℂ m s ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩)ᵀ) := by
  rw [bdfBlockOp_def, bdfBlockOp_def, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    show K.map Complex.ofReal * V_m.map Complex.ofReal = V_m.map Complex.ofReal *
        T_m.map Complex.ofReal + V_next.map Complex.ofReal * t_next.map Complex.ofReal *
        (blockSelector ℂ m s ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩)ᵀ by
      simpa [map_ofReal_mul, Matrix.map_add, Matrix.transpose_map] using
        congr_arg (Matrix.map · Complex.ofReal) hArn.2.2, smul_add, add_assoc]
/-- Shifted inverse block Arnoldi relation (`eq:blockshiftedArnoldi`, lines 940–945, repaired with
`I_{sm}` in `S_i` and factor `τ β`). -/
theorem blockShiftedArnoldi_inv (hArn : IsBlockArnoldiRel K V_m T_m V_next t_next) {τ β : ℝ} {z : ℂ}
    (hK : IsUnit (bdfBlockOp τ β K z)) (hT : IsUnit (bdfBlockOp τ β T_m z)) :
    (bdfBlockOp τ β K z)⁻¹ * V_m.map Complex.ofReal = V_m.map Complex.ofReal *
      (bdfBlockOp τ β T_m z)⁻¹ - ((τ * β : ℝ) : ℂ) • ((bdfBlockOp τ β K z)⁻¹ *
      V_next.map Complex.ofReal * t_next.map Complex.ofReal * (blockSelector ℂ m s ⟨m - 1,
        Nat.sub_lt (NeZero.pos m) one_pos⟩)ᵀ * (bdfBlockOp τ β T_m z)⁻¹) := by
  have hrel := congr_arg ((bdfBlockOp τ β K z)⁻¹ * · * (bdfBlockOp τ β T_m z)⁻¹)
    (blockShiftedArnoldi hArn τ β z)
  rw [← Matrix.mul_assoc (bdfBlockOp τ β K z)⁻¹, Matrix.nonsing_inv_mul _
      ((bdfBlockOp τ β K z).isUnit_iff_isUnit_det.mp hK), Matrix.one_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at hrel
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _
    ((bdfBlockOp τ β T_m z).isUnit_iff_isUnit_det.mp hT), Matrix.mul_one] at hrel
  simpa only [Matrix.mul_assoc] using eq_sub_of_add_eq hrel.symm
end BlockArnoldi

/-! ### 5. Repaired Block Projection Proposition (Lines 954–1007) -/

/-- Shifted block `H_i = ((1 - π_i^(s)) I_n + τ β K)⁻¹ 𝒱_{m+1} ∈ ℂ^{n × s}`. -/
noncomputable def blockProjH (ℓ s : ℕ) (α : ℕ → ℝ) (τ β : ℝ) {n : ℕ} (K : Matrix (Fin n) (Fin n)
    ℝ) (V_next : Matrix (Fin n) (Fin s) ℝ) (i : Fin ℓ) : Matrix (Fin n) (Fin s) ℂ :=
  (bdfBlockOp τ β K (bdfEig ℓ s α i))⁻¹ * V_next.map Complex.ofReal
theorem blockProjH_def (ℓ s : ℕ) (α : ℕ → ℝ) (τ β : ℝ) {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (V_next : Matrix (Fin n) (Fin s) ℝ) (i : Fin ℓ) : blockProjH ℓ s α τ β K V_next i =
    (bdfBlockOp τ β K (bdfEig ℓ s α i))⁻¹ * V_next.map Complex.ofReal := by rfl
/-- Shifted reduced block `S_i = ((1 - π_i^(s)) I_{sm} + τ β T_m)⁻¹ ∈ ℂ^{sm × sm}`
(repairing `I_m` to `I_{sm}`). -/
noncomputable def blockProjS (ℓ s : ℕ) (α : ℕ → ℝ) (τ β : ℝ) {m : ℕ}
    (T_m : Matrix (Fin (s * m)) (Fin (s * m)) ℝ) (i : Fin ℓ) :
    Matrix (Fin (s * m)) (Fin (s * m)) ℂ := (bdfBlockOp τ β T_m (bdfEig ℓ s α i))⁻¹
theorem blockProjS_def (ℓ s : ℕ) (α : ℕ → ℝ) (τ β : ℝ) {m : ℕ}
    (T_m : Matrix (Fin (s * m)) (Fin (s * m)) ℝ) (i : Fin ℓ) :
    blockProjS ℓ s α τ β T_m i = (bdfBlockOp τ β T_m (bdfEig ℓ s α i))⁻¹ := by rfl

section BlockProjection
variable (ℓ s n m : ℕ) [NeZero m] (α : ℕ → ℝ) (τ β : ℝ)

section BlockProjectionDefs
variable (K : Matrix (Fin n) (Fin n) ℝ) (V_m : Matrix (Fin n) (Fin (s * m)) ℝ)
  (V_next : Matrix (Fin n) (Fin s) ℝ) (T_m : Matrix (Fin (s * m)) (Fin (s * m)) ℝ)
  (t_next : Matrix (Fin s) (Fin s) ℝ)

/-- Repaired residual-projection matrix `𝒮_m ∈ ℂ^{s n × s²m}` with `n × sm` `(k, h)` blocks. -/
noncomputable def blockProjS_m : Matrix (Fin s × Fin n) (Fin s × Fin (s * m)) ℂ :=
  Matrix.of fun ka hb ↦ (∑ i : Fin ℓ, (bdfGamma ℓ s α i ka.1 * bdfTheta ℓ s i hb.1) •
    (((τ * β : ℝ) : ℂ) • (blockProjH ℓ s α τ β K V_next i * t_next.map Complex.ofReal *
      (blockSelector ℂ m s ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩)ᵀ *
      blockProjS ℓ s α τ β T_m i))) ka.2 hb.2
theorem blockProjS_m_def : blockProjS_m ℓ s n m α τ β K V_next T_m t_next = Matrix.of fun ka hb ↦
    (∑ i : Fin ℓ, (bdfGamma ℓ s α i ka.1 * bdfTheta ℓ s i hb.1) • (((τ * β : ℝ) : ℂ) •
      (blockProjH ℓ s α τ β K V_next i * t_next.map Complex.ofReal * (blockSelector ℂ m s ⟨m - 1,
        Nat.sub_lt (NeZero.pos m) one_pos⟩)ᵀ * blockProjS ℓ s α τ β T_m i))) ka.2 hb.2 := by rfl
theorem blockProjS_m_apply (k : Fin s) (a : Fin n) (h : Fin s) (b : Fin (s * m)) :
    blockProjS_m ℓ s n m α τ β K V_next T_m t_next (k, a) (h, b) = (∑ i : Fin ℓ, (bdfGamma ℓ s α i
      k * bdfTheta ℓ s i h) • (((τ * β : ℝ) : ℂ) • (blockProjH ℓ s α τ β K V_next i *
        t_next.map Complex.ofReal * (blockSelector ℂ m s ⟨m - 1, Nat.sub_lt (NeZero.pos m)
          one_pos⟩)ᵀ * blockProjS ℓ s α τ β T_m i))) a b := by rfl

/-- Repaired Galerkin-projection matrix `𝒯_m ∈ ℂ^{s²m × s²m}` with `sm × sm` `(k, h)` blocks. -/
noncomputable def blockProjT_m : Matrix (Fin s × Fin (s * m)) (Fin s × Fin (s * m)) ℂ :=
  Matrix.of fun ka hb ↦ (∑ i : Fin ℓ, (bdfGamma ℓ s α i ka.1 * bdfTheta ℓ s i hb.1) •
    (blockProjS ℓ s α τ β T_m i - ((τ * β : ℝ) : ℂ) • ((V_m.map Complex.ofReal)ᵀ * blockProjH ℓ s
      α τ β K V_next i * t_next.map Complex.ofReal * (blockSelector ℂ m s ⟨m - 1, Nat.sub_lt
        (NeZero.pos m) one_pos⟩)ᵀ * blockProjS ℓ s α τ β T_m i))) ka.2 hb.2
theorem blockProjT_m_def : blockProjT_m ℓ s n m α τ β K V_m V_next T_m t_next =
    Matrix.of fun ka hb ↦ (∑ i : Fin ℓ, (bdfGamma ℓ s α i ka.1 * bdfTheta ℓ s i hb.1) •
      (blockProjS ℓ s α τ β T_m i - ((τ * β : ℝ) : ℂ) • ((V_m.map Complex.ofReal)ᵀ * blockProjH ℓ
        s α τ β K V_next i * t_next.map Complex.ofReal * (blockSelector ℂ m s ⟨m - 1, Nat.sub_lt
          (NeZero.pos m) one_pos⟩)ᵀ * blockProjS ℓ s α τ β T_m i))) ka.2 hb.2 := by rfl
theorem blockProjT_m_apply (k : Fin s) (a : Fin (s * m)) (h : Fin s) (b : Fin (s * m)) :
    blockProjT_m ℓ s n m α τ β K V_m V_next T_m t_next (k, a) (h, b) = (∑ i : Fin ℓ, (bdfGamma ℓ s
      α i k * bdfTheta ℓ s i h) • (blockProjS ℓ s α τ β T_m i - ((τ * β : ℝ) : ℂ) •
        ((V_m.map Complex.ofReal)ᵀ * blockProjH ℓ s α τ β K V_next i * t_next.map Complex.ofReal *
          (blockSelector ℂ m s ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩)ᵀ *
          blockProjS ℓ s α τ β T_m i))) a b := by rfl
end BlockProjectionDefs

private lemma one_kronecker_mul_block_apply {s n p q : ℕ} (A : Matrix (Fin n) (Fin p) ℂ)
    (M : Matrix (Fin s × Fin p) (Fin s × Fin q) ℂ) (k : Fin s) (a : Fin n) (h : Fin s)
    (b : Fin q) : (((1 : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ A) * M) (k, a) (h, b) =
    ∑ c : Fin p, A a c * M (k, c) (h, b) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k (fun _ _ hk' ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.kroneckerMap_apply, hk'.symm]) (by simp)]
  simp [Matrix.kroneckerMap_apply]
private lemma sum_sum_mul_eq {ℓ p q r : ℕ} (c : Fin ℓ → ℂ) (A : Fin ℓ → Matrix (Fin p) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin r) ℂ) (a : Fin p) (b : Fin r) :
    ∑ k : Fin q, (∑ i : Fin ℓ, c i * A i a k) * B k b = ∑ i : Fin ℓ, c i * (A i * B) a b := by
  simp only [Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sum_mul_sum_eq {ℓ p q r : ℕ} (c : Fin ℓ → ℂ) (A : Matrix (Fin p) (Fin q) ℂ)
    (B : Fin ℓ → Matrix (Fin q) (Fin r) ℂ) (a : Fin p) (b : Fin r) :
    ∑ k : Fin q, A a k * ∑ i : Fin ℓ, c i * B i k b = ∑ i : Fin ℓ, c i * (A * B i) a b := by
  simp only [Finset.mul_sum, Matrix.mul_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma blockProj_inner_mul_kronecker {K : Matrix (Fin n) (Fin n) ℝ}
    {V_m : Matrix (Fin n) (Fin (s * m)) ℝ} {T_m : Matrix (Fin (s * m)) (Fin (s * m)) ℝ}
    {V_next : Matrix (Fin n) (Fin s) ℝ} {t_next : Matrix (Fin s) (Fin s) ℝ}
    (hArn : IsBlockArnoldiRel K V_m T_m V_next t_next)
    (hK : ∀ i : Fin ℓ, IsUnit (bdfBlockOp τ β K (bdfEig ℓ s α i)))
    (hT : ∀ i : Fin ℓ, IsUnit (bdfBlockOp τ β T_m (bdfEig ℓ s α i))) :
    bdfInnerOperator ℓ s α τ β K * (1 ⊗ₖ V_m.map Complex.ofReal) =
      (1 ⊗ₖ V_m.map Complex.ofReal) * (1 + blockProjT_m ℓ s n m α τ β K V_m V_next T_m t_next)
      - (1 - 1 ⊗ₖ (V_m.map Complex.ofReal * (V_m.map Complex.ofReal)ᵀ)) *
        blockProjS_m ℓ s n m α τ β K V_next T_m t_next := by
  set Vc := V_m.map Complex.ofReal; set Is : Matrix (Fin s) (Fin s) ℂ := 1
  let Sm := blockProjS_m ℓ s n m α τ β K V_next T_m t_next
  let Tm := blockProjT_m ℓ s n m α τ β K V_m V_next T_m t_next
  set M_sum : Matrix (Fin s × Fin (s * m)) (Fin s × Fin (s * m)) ℂ := Matrix.of fun ka hb ↦
    (∑ i : Fin ℓ, (bdfGamma ℓ s α i ka.1 * bdfTheta ℓ s i hb.1) •
      blockProjS ℓ s α τ β T_m i) ka.2 hb.2
  have hT_eq : Tm = M_sum - (Is ⊗ₖ Vcᵀ) * Sm := by
    ext ⟨k, a⟩ ⟨h, b⟩; dsimp only [Tm, Sm]
    rw [Matrix.sub_apply, blockProjT_m_apply, one_kronecker_mul_block_apply]
    simp only [M_sum, Matrix.of_apply, blockProjS_m_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]; congr 1
    simpa only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, Vc] using
      (sum_mul_sum_eq (fun i ↦ bdfGamma ℓ s α i k * bdfTheta ℓ s i h) Vcᵀ (fun i ↦ ((τ * β : ℝ) :
        ℂ) • (blockProjH ℓ s α τ β K V_next i * t_next.map Complex.ofReal * (blockSelector ℂ m s
          ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩)ᵀ * blockProjS ℓ s α τ β T_m i)) a b).symm
  change _ = (Is ⊗ₖ Vc) * (1 + Tm) - (1 - Is ⊗ₖ (Vc * Vcᵀ)) * Sm
  rw [show (Is ⊗ₖ Vc) * (1 + Tm) - (1 - Is ⊗ₖ (Vc * Vcᵀ)) * Sm = (Is ⊗ₖ Vc) * (1 + M_sum) - Sm by
    rw [hT_eq, show Is ⊗ₖ (Vc * Vcᵀ) = (Is ⊗ₖ Vc) * (Is ⊗ₖ Vcᵀ) by rw [← Matrix.mul_kronecker_mul,
      Matrix.mul_one]]; simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc]; abel]
  ext ⟨k, a⟩ ⟨h, b⟩; dsimp only [Sm]
  rw [Matrix.sub_apply, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_eq_single h (fun _ _ hh' ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [Matrix.kroneckerMap_apply, Is, hh']) (by simp)]
  simp only [Matrix.kroneckerMap_apply, Is, Matrix.one_apply, ↓reduceIte, one_mul,
    bdfInnerOperator_block_apply ℓ s α τ β K hK, add_mul, one_kronecker_mul_block_apply, M_sum,
    Matrix.of_apply, blockProjS_m_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, show (∑ c : Fin n, (if k = h then if a = c then (1 : ℂ) else 0
      else 0) * Vc c b) = (if k = h then 1 else 0) * Vc a b from by by_cases hkh : k = h <;>
        simp [hkh], sum_sum_mul_eq (fun i ↦ bdfGamma ℓ s α i k * bdfTheta ℓ s i h) _ Vc a b,
    sum_mul_sum_eq (fun i ↦ bdfGamma ℓ s α i k * bdfTheta ℓ s i h) Vc _ a b]
  simp_rw [Vc, blockShiftedArnoldi_inv hArn (hK _) (hT _), Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib, blockProjS_def, blockProjH_def]; ring

section PropResults
variable {K : Matrix (Fin n) (Fin n) ℝ} {V_m : Matrix (Fin n) (Fin (s * m)) ℝ}
  {T_m : Matrix (Fin (s * m)) (Fin (s * m)) ℝ} {V_next : Matrix (Fin n) (Fin s) ℝ}
  {t_next : Matrix (Fin s) (Fin s) ℝ} {V₁ : Matrix (Fin n) (Fin s) ℝ}
  {B_s : Matrix (Fin n) (Fin s) ℂ} {β_hat : Matrix (Fin s) (Fin s) ℂ}
variable (hArn : IsBlockArnoldiRel K V_m T_m V_next t_next)
  (hK : ∀ i : Fin ℓ, IsUnit (bdfBlockOp τ β K (bdfEig ℓ s α i)))
  (hT : ∀ i : Fin ℓ, IsUnit (bdfBlockOp τ β T_m (bdfEig ℓ s α i)))
  (hV₁ : V_m * blockSelector ℝ m s 0 = V₁) (hB : B_s = V₁.map Complex.ofReal * β_hat)
include hArn hK hT hV₁ hB

/-- **Proposition (residual decomposition, lines 954–965)**: for `B^(s) = V₁ β̂` with
`V₁ = V_m (e₀ ⊗ I_s)`, `r_m = J_ℓ^(s) (I_s ⊗ V_m) y_m - b^(s)` decomposes as
`(I_s ⊗ V_m)((I_{s²m} + 𝒯_m) y_m - ((e₀ ⊗ I_s) β̂).vec) - (I - I_s ⊗ V_m V_mᵀ) 𝒮_m y_m`. -/
theorem blockProj_residual_eq (y_m : Fin s × Fin (s * m) → ℂ) :
    bdfInnerOperator ℓ s α τ β K *ᵥ ((1 ⊗ₖ V_m.map Complex.ofReal) *ᵥ y_m) - B_s.vec =
      (1 ⊗ₖ V_m.map Complex.ofReal) *ᵥ ((1 + blockProjT_m ℓ s n m α τ β K V_m V_next T_m
          t_next) *ᵥ y_m - (blockSelector ℂ m s 0 * β_hat).vec) -
        (1 - 1 ⊗ₖ (V_m.map Complex.ofReal * (V_m.map Complex.ofReal)ᵀ)) *ᵥ
          (blockProjS_m ℓ s n m α τ β K V_next T_m t_next *ᵥ y_m) := by
  rw [Matrix.mulVec_mulVec, blockProj_inner_mul_kronecker ℓ s n m α τ β hArn hK hT,
    Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub,
    show B_s.vec = (1 ⊗ₖ V_m.map Complex.ofReal) *ᵥ (blockSelector ℂ m s 0 * β_hat).vec by rw [
      Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one, ← Matrix.mul_assoc,
      ← map_blockSelector Complex.ofReal Complex.ofReal_zero Complex.ofReal_one, ← map_ofReal_mul,
      hV₁, hB]]; abel

/-- **Proposition (Galerkin equivalence, lines 980–987)**: under `V_mᵀ V_m = I_{sm}`,
imposing `(I_s ⊗ V_mᵀ) r_m = 0` is equivalent to `(I_{s²m} + 𝒯_m) y_m = ((e₀ ⊗ I_s) β̂).vec`. -/
theorem blockProj_galerkin_iff (y_m : Fin s × Fin (s * m) → ℂ) :
    ((1 : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ (V_m.map Complex.ofReal)ᵀ) *ᵥ
        (bdfInnerOperator ℓ s α τ β K *ᵥ ((1 ⊗ₖ V_m.map Complex.ofReal) *ᵥ y_m) - B_s.vec) = 0 ↔
      (1 + blockProjT_m ℓ s n m α τ β K V_m V_next T_m t_next) *ᵥ y_m =
        (blockSelector ℂ m s 0 * β_hat).vec := by
  have hVorth : (V_m.map Complex.ofReal)ᵀ * V_m.map Complex.ofReal = 1 := by
    simpa [map_ofReal_mul, Matrix.transpose_map] using
      congr_arg (Matrix.map · Complex.ofReal) hArn.1
  rw [blockProj_residual_eq ℓ s n m α τ β hArn hK hT hV₁ hB y_m, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hVorth,
    Matrix.one_kronecker_one, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_sub,
    Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, hVorth,
    Matrix.one_mul, sub_self, Matrix.zero_mulVec, sub_zero, sub_eq_zero]

/-- **Proposition (residual norm equality, lines 990–993)**: when `y_m` solves
`(I_{s²m} + 𝒯_m) y_m = ((e₀ ⊗ I_s) β̂).vec`, the Euclidean residual norm equals
`‖(I - I_s ⊗ V_m V_mᵀ) 𝒮_m y_m‖₂`. -/
theorem blockProj_residual_norm_eq_of_galerkin {y_m : Fin s × Fin (s * m) → ℂ}
    (hGal : (1 + blockProjT_m ℓ s n m α τ β K V_m V_next T_m t_next) *ᵥ y_m =
      (blockSelector ℂ m s 0 * β_hat).vec) :
    ‖WithLp.toLp 2 (bdfInnerOperator ℓ s α τ β K *ᵥ ((1 ⊗ₖ V_m.map Complex.ofReal) *ᵥ y_m) -
      B_s.vec)‖ = ‖WithLp.toLp 2 ((1 - (1 : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ
        (V_m.map Complex.ofReal * (V_m.map Complex.ofReal)ᵀ)) *ᵥ
        (blockProjS_m ℓ s n m α τ β K V_next T_m t_next *ᵥ y_m))‖ := by
  rw [blockProj_residual_eq ℓ s n m α τ β hArn hK hT hV₁ hB y_m, hGal, sub_self,
    Matrix.mulVec_zero, zero_sub, WithLp.toLp_neg, norm_neg]
end PropResults
end BlockProjection

end Papers.arxiv_2304_12597
