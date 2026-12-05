module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinsuke Iwao, "On flagged $K$-theoretic
   symmetric polynomials", arXiv:2306.00304 (v1), https://arxiv.org/abs/2306.00304v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00304.VertexSeries
public import PaperLib.Algebra.Vertex.FreeFermion.Wick

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Fermionic Description Setup and Interval-Telescoping Adjoint Reduction

This module defines the right-hand side of Theorem `\ref{thm:main}` (`\eqref{eq:main_expression}`)
of `arXiv:2306.00304v1` (`main.tex:460-478`) and formalizes Step 1 of its proof
(`main.tex:479-569`), reducing `mainFermionicVev` to the conjugated product
`⟨-r| revProdFin (conjB ...) * prodFin (conjA ...) |-r⟩` by telescoping the bosonic intervals and
rewriting the negative vertex insertions into iterated `Ad` shifts. All declarations hold under
standard Lean axioms.

## Main declarations

* `fPrev`, `gPrev`, `gLast`: sequence-predecessor helpers with boundary conventions `f_0 = 0`,
  `g_0 = 1`, and `g_r`.
* `mainDualFactor`, `mainPrimFactor`, `mainFermionicOp`, `mainFermionicVev`,
  `mainFermionicVevYD`: the fermionic operator product and shifted-vacuum expectation value in
  `\eqref{eq:main_expression}`.
* `innerA`, `innerB`, `conjA`, `conjB`: conjugated single-mode operator series `A_i` and `B_j`
  from `\eqref{eq:tocyuu}`.
* `mainFermionicVev_eq_conj`: reduction of `mainFermionicVev` to
  `⟨-r| revProdFin (conjB ...) * prodFin (conjA ...) |-r⟩`.

## Source correspondence

* Section 3.2, Theorem `\ref{thm:main}` RHS `\eqref{eq:main_expression}` (`main.tex:460-478`):
  `mainFermionicVev`, `mainFermionicVevYD`.
* Section 3.2 Step 1 (`main.tex:479-569`, `\eqref{eq:tocyuu}`): `innerA`, `innerB`, `conjA`,
  `conjB`, `mainFermionicVev_eq_conj`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00304

open FreeFermion

/-! ### Boundary helpers and fermionic expression for Theorem `\ref{thm:main}` -/

section Definitions

/-- Predecessor `f_{i-1}` in `Fin r → ℤ` with sentinel `f_0 = 0`. -/
def fPrev {r : ℕ} (f : Fin r → ℤ) (i : Fin r) : ℤ :=
  if h : i.val = 0 then 0 else f ⟨i.val - 1, by omega⟩

theorem fPrev_def {r : ℕ} (f : Fin r → ℤ) (i : Fin r) :
    fPrev f i = if h : i.val = 0 then 0 else f ⟨i.val - 1, by omega⟩ := by
  rw [fPrev]

@[simp]
theorem fPrev_zero {r : ℕ} (f : Fin (r + 1) → ℤ) : fPrev f 0 = 0 := by
  simp [fPrev]

@[simp]
theorem fPrev_succ {r : ℕ} (f : Fin (r + 1) → ℤ) (i : Fin r) :
    fPrev f i.succ = f i.castSucc := by
  simp [fPrev]; rfl

/-- Prefix restriction identity `fPrev f i.castSucc = fPrev (fun k ↦ f k.castSucc) i`. -/
theorem fPrev_castSucc {r : ℕ} (f : Fin (r + 1) → ℤ) (i : Fin r) :
    fPrev f i.castSucc = fPrev (fun k ↦ f k.castSucc) i := by
  by_cases hi : i.val = 0
  · simp [fPrev, hi]
  · simp [fPrev, hi]

/-- Predecessor `g_{j-1}` in `Fin r → ℤ` with sentinel `g_0 = 1`. -/
def gPrev {r : ℕ} (g : Fin r → ℤ) (j : Fin r) : ℤ :=
  if h : j.val = 0 then 1 else g ⟨j.val - 1, by omega⟩

theorem gPrev_def {r : ℕ} (g : Fin r → ℤ) (j : Fin r) :
    gPrev g j = if h : j.val = 0 then 1 else g ⟨j.val - 1, by omega⟩ := by
  rw [gPrev]

@[simp]
theorem gPrev_zero {r : ℕ} (g : Fin (r + 1) → ℤ) : gPrev g 0 = 1 := by
  simp [gPrev]

@[simp]
theorem gPrev_succ {r : ℕ} (g : Fin (r + 1) → ℤ) (j : Fin r) :
    gPrev g j.succ = g j.castSucc := by
  simp [gPrev]; rfl

/-- Prefix restriction identity `gPrev g j.castSucc = gPrev (fun k ↦ g k.castSucc) j`. -/
theorem gPrev_castSucc {r : ℕ} (g : Fin (r + 1) → ℤ) (j : Fin r) :
    gPrev g j.castSucc = gPrev (fun k ↦ g k.castSucc) j := by
  by_cases hj : j.val = 0
  · simp [gPrev, hj]
  · simp [gPrev, hj]

/-- Last entry `g_r` of `g : Fin r → ℤ`, defaulting to `1` when `r = 0`. -/
def gLast {r : ℕ} (g : Fin r → ℤ) : ℤ :=
  if h : r = 0 then 1 else g ⟨r - 1, by omega⟩

theorem gLast_def {r : ℕ} (g : Fin r → ℤ) :
    gLast g = if h : r = 0 then 1 else g ⟨r - 1, by omega⟩ := by
  rw [gLast]

@[simp]
theorem gLast_zero (g : Fin 0 → ℤ) : gLast g = 1 := by
  simp [gLast]

@[simp]
theorem gLast_succ {r : ℕ} (g : Fin (r + 1) → ℤ) : gLast g = g (Fin.last r) := by
  simp [gLast, Fin.last]

/-- Last entry `f_r` of `f : Fin r → ℤ`, defaulting to `0` when `r = 0`. -/
private def fLast {r : ℕ} (f : Fin r → ℤ) : ℤ :=
  if h : r = 0 then 0 else f ⟨r - 1, by omega⟩

@[simp]
private theorem fLast_zero (f : Fin 0 → ℤ) : fLast f = 0 := by
  simp [fLast]

@[simp]
private theorem fLast_succ {r : ℕ} (f : Fin (r + 1) → ℤ) : fLast f = f (Fin.last r) := by
  simp [fLast, Fin.last]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Factor `j` of the reverse product in `\eqref{eq:main_expression}`:
`ψ*_{μ_j - j} e^{H^*(-β)} e^{-H(x^{[g_j - 1 / g_{j-1}]})}`. -/
def mainDualFactor (x : ℤ → R) {r : ℕ} (mu : Fin r → ℕ) (g : Fin r → ℤ) (j : Fin r) :
    PowerSeries (Module.End R (FockSpace R)) :=
  PowerSeries.C (psiStarEnd ((mu j : ℤ) - ((j : ℤ) + 1))) *
    (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) *
    PowerSeries.C (expPosVertex x (gPrev g j - 1) (g j))

theorem mainDualFactor_def (x : ℤ → R) {r : ℕ} (mu : Fin r → ℕ) (g : Fin r → ℤ) (j : Fin r) :
    mainDualFactor (R := R) x mu g j =
      PowerSeries.C (psiStarEnd ((mu j : ℤ) - ((j : ℤ) + 1))) *
        (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) *
        PowerSeries.C (expPosVertex x (gPrev g j - 1) (g j)) := by
  rw [mainDualFactor]

/-- Factor `i` of the forward product in `\eqref{eq:main_expression}`:
`e^{H(x^{[f_i / f_{i-1}+1]})} ψ_{λ_i - i} e^{-H^*(-β)}`. -/
def mainPrimFactor (x : ℤ → R) {r : ℕ} (lam : Fin r → ℕ) (f : Fin r → ℤ) (i : Fin r) :
    PowerSeries (Module.End R (FockSpace R)) :=
  PowerSeries.C (expPosVertex x (f i) (fPrev f i + 1)) *
    PowerSeries.C (psiEnd ((lam i : ℤ) - ((i : ℤ) + 1))) *
    (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R)))

theorem mainPrimFactor_def (x : ℤ → R) {r : ℕ} (lam : Fin r → ℕ) (f : Fin r → ℤ) (i : Fin r) :
    mainPrimFactor (R := R) x lam f i =
      PowerSeries.C (expPosVertex x (f i) (fPrev f i + 1)) *
        PowerSeries.C (psiEnd ((lam i : ℤ) - ((i : ℤ) + 1))) *
        (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) := by
  rw [mainPrimFactor]

/-- Complete operator product inside `\eqref{eq:main_expression}`. -/
def mainFermionicOp (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ) (f g : Fin r → ℤ) :
    PowerSeries (Module.End R (FockSpace R)) :=
  revProdFin (mainDualFactor x mu g) * prodFin (mainPrimFactor x lam f)

theorem mainFermionicOp_def (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ) (f g : Fin r → ℤ) :
    mainFermionicOp (R := R) x r lam mu f g =
      revProdFin (mainDualFactor x mu g) * prodFin (mainPrimFactor x lam f) := by
  rw [mainFermionicOp]

/-- Shifted-vacuum expectation value on the right-hand side of `\eqref{eq:main_expression}`. -/
def mainFermionicVev (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ) (f g : Fin r → ℤ) :
    PowerSeries R :=
  vevSeries (shiftedDualVacuum R (-(r : ℤ))) (mainFermionicOp x r lam mu f g)
    (shiftedVacuum (-(r : ℤ)))

theorem mainFermionicVev_def (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ) (f g : Fin r → ℤ) :
    mainFermionicVev x r lam mu f g =
      vevSeries (shiftedDualVacuum R (-(r : ℤ))) (mainFermionicOp x r lam mu f g)
        (shiftedVacuum (-(r : ℤ))) := by
  rw [mainFermionicVev]

/-- `YoungDiagram` specialization of `mainFermionicVev`. -/
def mainFermionicVevYD (x : ℤ → R) (r : ℕ) (lam mu : YoungDiagram) (f g : Fin r → ℤ) :
    PowerSeries R :=
  mainFermionicVev x r (fun i ↦ lam.rowLen i) (fun j ↦ mu.rowLen j) f g

theorem mainFermionicVevYD_def (x : ℤ → R) (r : ℕ) (lam mu : YoungDiagram) (f g : Fin r → ℤ) :
    mainFermionicVevYD x r lam mu f g =
      mainFermionicVev x r (fun i ↦ lam.rowLen i) (fun j ↦ mu.rowLen j) f g := by
  rw [mainFermionicVevYD]

end Definitions

/-! ### Step 1: Telescoping intervals and `Ad` rewriting -/

section StepOne

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma prodFin_interval_telescope (x : ℤ → R) {r : ℕ} (f : Fin r → ℤ)
    (M : Fin r → PowerSeries (Module.End R (FockSpace R))) :
    prodFin (fun i : Fin r ↦ PowerSeries.C (expPosVertex x (f i) (fPrev f i + 1)) * M i) =
      prodFin (fun i : Fin r ↦
          PowerSeries.C (expPosVertex x (f i) 1) * M i *
            PowerSeries.C (expPosVertex x 0 (f i + 1))) *
        PowerSeries.C (expPosVertex x (fLast f) 1) := by
  induction r with
  | zero =>
    simp only [prodFin_zero, fLast_zero]
    rw [show (0 : ℤ) = 1 - 1 from rfl, expPosVertex_pred, map_one, one_mul]
  | succ r ih =>
    rw [prodFin_succ_last, prodFin_succ_last]
    have hprev : (fun i : Fin r ↦
        PowerSeries.C (expPosVertex x (f i.castSucc) (fPrev f i.castSucc + 1)) * M i.castSucc) =
        fun i : Fin r ↦ PowerSeries.C (expPosVertex x (f i.castSucc)
          (fPrev (fun k ↦ f k.castSucc) i + 1)) * M i.castSucc := by
      funext i; rw [fPrev_castSucc]
    rw [hprev, ih (fun k ↦ f k.castSucc) (fun k ↦ M k.castSucc)]
    have hmid :
        expPosVertex x (fLast (fun k : Fin r ↦ f k.castSucc)) 1 *
            expPosVertex x (f (Fin.last r)) (fPrev f (Fin.last r) + 1) =
          expPosVertex x (f (Fin.last r)) 1 := by
      cases r with
      | zero =>
        rw [show Fin.last 0 = (0 : Fin (0 + 1)) from rfl, fPrev_zero, fLast_zero]
        rw [show (0 : ℤ) + 1 = 1 from zero_add 1,
          show (0 : ℤ) = 1 - 1 from rfl, expPosVertex_pred, one_mul]
      | succ r =>
        have hfl : fLast (fun k : Fin (r + 1) ↦ f k.castSucc) = fPrev f (Fin.last (r + 1)) := by
          simp [fLast_succ, fPrev, Fin.last]
        rw [hfl, expPosVertex_comm, expPosVertex_split]
    have hinv :
        expPosVertex x 0 (f (Fin.last r) + 1) * expPosVertex x (f (Fin.last r)) 1 = 1 :=
      expPosVertex_inv_mul x (f (Fin.last r)) 1
    let Q := prodFin (fun i : Fin r ↦
      PowerSeries.C (expPosVertex x (f i.castSucc) 1) * M i.castSucc *
        PowerSeries.C (expPosVertex x 0 (f i.castSucc + 1)))
    have hL :
        Q * PowerSeries.C (expPosVertex x (fLast fun k ↦ f k.castSucc) 1) *
            (PowerSeries.C (expPosVertex x (f (Fin.last r)) (fPrev f (Fin.last r) + 1)) *
              M (Fin.last r)) =
          Q * PowerSeries.C (expPosVertex x (f (Fin.last r)) 1) * M (Fin.last r) := by
      calc
        Q * PowerSeries.C (expPosVertex x (fLast fun k ↦ f k.castSucc) 1) *
            (PowerSeries.C (expPosVertex x (f (Fin.last r)) (fPrev f (Fin.last r) + 1)) *
              M (Fin.last r))
          = Q * (PowerSeries.C (expPosVertex x (fLast fun k ↦ f k.castSucc) 1) *
              PowerSeries.C (expPosVertex x (f (Fin.last r)) (fPrev f (Fin.last r) + 1))) *
              M (Fin.last r) := by simp only [mul_assoc]
        _ = Q * PowerSeries.C (expPosVertex x (f (Fin.last r)) 1) * M (Fin.last r) := by
            rw [← map_mul, hmid]
    have hR :
        Q * (PowerSeries.C (expPosVertex x (f (Fin.last r)) 1) * M (Fin.last r) *
              PowerSeries.C (expPosVertex x 0 (f (Fin.last r) + 1))) *
            PowerSeries.C (expPosVertex x (fLast f) 1) =
          Q * PowerSeries.C (expPosVertex x (f (Fin.last r)) 1) * M (Fin.last r) := by
      rw [fLast_succ]
      calc
        Q * (PowerSeries.C (expPosVertex x (f (Fin.last r)) 1) * M (Fin.last r) *
              PowerSeries.C (expPosVertex x 0 (f (Fin.last r) + 1))) *
            PowerSeries.C (expPosVertex x (f (Fin.last r)) 1)
          = Q * PowerSeries.C (expPosVertex x (f (Fin.last r)) 1) * M (Fin.last r) *
              (PowerSeries.C (expPosVertex x 0 (f (Fin.last r) + 1)) *
                PowerSeries.C (expPosVertex x (f (Fin.last r)) 1)) := by
              simp only [mul_assoc]
        _ = Q * PowerSeries.C (expPosVertex x (f (Fin.last r)) 1) * M (Fin.last r) := by
            rw [← map_mul, hinv, map_one, mul_one]
    exact hL.trans hR.symm

private lemma revProdFin_interval_telescope (x : ℤ → R) {r : ℕ} (g : Fin r → ℤ)
    (N : Fin r → PowerSeries (Module.End R (FockSpace R))) :
    revProdFin (fun j : Fin r ↦ N j * PowerSeries.C (expPosVertex x (gPrev g j - 1) (g j))) =
      PowerSeries.C (expPosVertex x 0 (gLast g)) *
        revProdFin (fun j : Fin r ↦
          PowerSeries.C (expPosVertex x (g j - 1) 1) * N j *
            PowerSeries.C (expPosVertex x 0 (g j))) := by
  induction r with
  | zero =>
    simp only [revProdFin_zero, gLast_zero]
    rw [show (0 : ℤ) = 1 - 1 from rfl, expPosVertex_pred, map_one, mul_one]
  | succ r ih =>
    rw [revProdFin_succ_last, revProdFin_succ_last]
    have hprev : (fun j : Fin r ↦
        N j.castSucc * PowerSeries.C (expPosVertex x (gPrev g j.castSucc - 1) (g j.castSucc))) =
        fun j : Fin r ↦ N j.castSucc *
          PowerSeries.C (expPosVertex x (gPrev (fun k ↦ g k.castSucc) j - 1) (g j.castSucc)) := by
      funext j; rw [gPrev_castSucc]
    rw [hprev, ih (fun k ↦ g k.castSucc) (fun k ↦ N k.castSucc)]
    have hmid :
        expPosVertex x (gPrev g (Fin.last r) - 1) (g (Fin.last r)) *
            expPosVertex x 0 (gLast (fun k : Fin r ↦ g k.castSucc)) =
          expPosVertex x 0 (g (Fin.last r)) := by
      cases r with
      | zero =>
        rw [show Fin.last 0 = (0 : Fin (0 + 1)) from rfl, gPrev_zero, gLast_zero]
        rw [show (0 : ℤ) = 1 - 1 from rfl, expPosVertex_pred, mul_one]
      | succ r =>
        have hgl : gLast (fun k : Fin (r + 1) ↦ g k.castSucc) = gPrev g (Fin.last (r + 1)) := by
          simp [gLast_succ, gPrev, Fin.last]
        rw [hgl, expPosVertex_comm]
        have hsp := expPosVertex_split x 0 (gPrev g (Fin.last (r + 1)) - 1) (g (Fin.last (r + 1)))
        simpa [sub_add_cancel] using hsp
    have hinv :
        expPosVertex x 0 (g (Fin.last r)) * expPosVertex x (g (Fin.last r) - 1) 1 = 1 := by
      simpa [sub_add_cancel] using expPosVertex_inv_mul x (g (Fin.last r) - 1) 1
    let Q := revProdFin (fun j : Fin r ↦
      PowerSeries.C (expPosVertex x (g j.castSucc - 1) 1) * N j.castSucc *
        PowerSeries.C (expPosVertex x 0 (g j.castSucc)))
    have hL :
        N (Fin.last r) *
            PowerSeries.C (expPosVertex x (gPrev g (Fin.last r) - 1) (g (Fin.last r))) *
            (PowerSeries.C (expPosVertex x 0 (gLast fun k ↦ g k.castSucc)) * Q) =
          N (Fin.last r) * PowerSeries.C (expPosVertex x 0 (g (Fin.last r))) * Q := by
      calc
        N (Fin.last r) *
            PowerSeries.C (expPosVertex x (gPrev g (Fin.last r) - 1) (g (Fin.last r))) *
            (PowerSeries.C (expPosVertex x 0 (gLast fun k ↦ g k.castSucc)) * Q)
          = N (Fin.last r) *
              (PowerSeries.C (expPosVertex x (gPrev g (Fin.last r) - 1) (g (Fin.last r))) *
                PowerSeries.C (expPosVertex x 0 (gLast fun k ↦ g k.castSucc))) * Q := by
              simp only [mul_assoc]
        _ = N (Fin.last r) * PowerSeries.C (expPosVertex x 0 (g (Fin.last r))) * Q := by
            rw [← map_mul, hmid]
    have hR :
        PowerSeries.C (expPosVertex x 0 (gLast g)) *
            (PowerSeries.C (expPosVertex x (g (Fin.last r) - 1) 1) * N (Fin.last r) *
              PowerSeries.C (expPosVertex x 0 (g (Fin.last r))) * Q) =
          N (Fin.last r) * PowerSeries.C (expPosVertex x 0 (g (Fin.last r))) * Q := by
      rw [gLast_succ]
      calc
        PowerSeries.C (expPosVertex x 0 (g (Fin.last r))) *
            (PowerSeries.C (expPosVertex x (g (Fin.last r) - 1) 1) * N (Fin.last r) *
              PowerSeries.C (expPosVertex x 0 (g (Fin.last r))) * Q)
          = (PowerSeries.C (expPosVertex x 0 (g (Fin.last r))) *
                PowerSeries.C (expPosVertex x (g (Fin.last r) - 1) 1)) *
              N (Fin.last r) * PowerSeries.C (expPosVertex x 0 (g (Fin.last r))) * Q := by
              simp only [mul_assoc]
        _ = N (Fin.last r) * PowerSeries.C (expPosVertex x 0 (g (Fin.last r))) * Q := by
            rw [← map_mul, hinv, map_one, one_mul]
    exact hL.trans hR.symm

/-- Inner conjugated primal factor
`e^{H^*(-β)} e^{H(x^{[f_i]})} ψ_a e^{-H^*(-β)} e^{-H(x^{[f_i]})}`. -/
def innerA (x : ℤ → R) (f_i a : ℤ) : PowerSeries (Module.End R (FockSpace R)) :=
  (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) *
    lhsGrothOp x f_i 1 a * PowerSeries.C (expPosVertex x 0 (f_i + 1))

theorem innerA_def (x : ℤ → R) (f_i a : ℤ) :
    innerA (R := R) x f_i a =
      (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) *
        lhsGrothOp x f_i 1 a * PowerSeries.C (expPosVertex x 0 (f_i + 1)) := by
  rw [innerA]

/-- Inner conjugated dual factor
`e^{H(x^{[g_j - 1]})} ψ*_b e^{H^*(-β)} e^{-H(x^{[g_j - 1]})} e^{-H^*(-β)}`. -/
def innerB (x : ℤ → R) (g_j b : ℤ) : PowerSeries (Module.End R (FockSpace R)) :=
  PowerSeries.C (expPosVertex x (g_j - 1) 1) * PowerSeries.C (psiStarEnd b) *
    (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) *
    PowerSeries.C (expPosVertex x 0 g_j) *
    (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R)))

theorem innerB_def (x : ℤ → R) (g_j b : ℤ) :
    innerB (R := R) x g_j b =
      PowerSeries.C (expPosVertex x (g_j - 1) 1) * PowerSeries.C (psiStarEnd b) *
        (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) *
        PowerSeries.C (expPosVertex x 0 g_j) *
        (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) := by
  rw [innerB]

/-- Conjugated `A_i` operator `e^{-H(x^{[g_r-1]})} A_i e^{H(x^{[g_r-1]})}`. -/
def conjA (x : ℤ → R) (r : ℕ) (lam : Fin r → ℕ) (f : Fin r → ℤ) (gLastVal : ℤ)
    (i : Fin r) : PowerSeries (Module.End R (FockSpace R)) :=
  PowerSeries.C (expPosVertex x 0 gLastVal) *
    ((↑(expNegBetaUnit R ^ ((r : ℤ) - 1 - (i : ℕ))) : PowerSeries (Module.End R (FockSpace R))) *
      innerA x (f i) ((lam i : ℤ) - ((i : ℤ) + 1)) *
      (↑(expNegBetaUnit R ^ (-((r : ℤ) - 1 - (i : ℕ)))) :
        PowerSeries (Module.End R (FockSpace R)))) *
    PowerSeries.C (expPosVertex x (gLastVal - 1) 1)

theorem conjA_def (x : ℤ → R) (r : ℕ) (lam : Fin r → ℕ) (f : Fin r → ℤ) (gLastVal : ℤ)
    (i : Fin r) :
    conjA x r lam f gLastVal i =
      PowerSeries.C (expPosVertex x 0 gLastVal) *
        ((↑(expNegBetaUnit R ^ ((r : ℤ) - 1 - (i : ℕ))) :
            PowerSeries (Module.End R (FockSpace R))) *
          innerA x (f i) ((lam i : ℤ) - ((i : ℤ) + 1)) *
          (↑(expNegBetaUnit R ^ (-((r : ℤ) - 1 - (i : ℕ)))) :
            PowerSeries (Module.End R (FockSpace R)))) *
        PowerSeries.C (expPosVertex x (gLastVal - 1) 1) := by
  rw [conjA]

/-- Conjugated `B_j` operator `e^{-H(x^{[g_r-1]})} B_j e^{H(x^{[g_r-1]})}`. -/
def conjB (x : ℤ → R) (r : ℕ) (mu : Fin r → ℕ) (g : Fin r → ℤ) (gLastVal : ℤ)
    (j : Fin r) : PowerSeries (Module.End R (FockSpace R)) :=
  PowerSeries.C (expPosVertex x 0 gLastVal) *
    ((↑(expNegBetaUnit R ^ ((r : ℤ) - 1 - (j : ℕ))) : PowerSeries (Module.End R (FockSpace R))) *
      innerB x (g j) ((mu j : ℤ) - ((j : ℤ) + 1)) *
      (↑(expNegBetaUnit R ^ (-((r : ℤ) - 1 - (j : ℕ)))) :
        PowerSeries (Module.End R (FockSpace R)))) *
    PowerSeries.C (expPosVertex x (gLastVal - 1) 1)

theorem conjB_def (x : ℤ → R) (r : ℕ) (mu : Fin r → ℕ) (g : Fin r → ℤ) (gLastVal : ℤ)
    (j : Fin r) :
    conjB x r mu g gLastVal j =
      PowerSeries.C (expPosVertex x 0 gLastVal) *
        ((↑(expNegBetaUnit R ^ ((r : ℤ) - 1 - (j : ℕ))) :
            PowerSeries (Module.End R (FockSpace R))) *
          innerB x (g j) ((mu j : ℤ) - ((j : ℤ) + 1)) *
          (↑(expNegBetaUnit R ^ (-((r : ℤ) - 1 - (j : ℕ)))) :
            PowerSeries (Module.End R (FockSpace R)))) *
        PowerSeries.C (expPosVertex x (gLastVal - 1) 1) := by
  rw [conjB]

/-- Rewriting `\eqref{eq:main_expression}` as `⟨-r| revProdFin (conjB) * prodFin (conjA) |-r⟩`. -/
theorem mainFermionicVev_eq_conj (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ)
    (f g : Fin r → ℤ) :
    mainFermionicVev x r lam mu f g =
      vevSeries (shiftedDualVacuum R (-(r : ℤ)))
        (revProdFin (conjB x r mu g (gLast g)) * prodFin (conjA x r lam f (gLast g)))
        (shiftedVacuum (-(r : ℤ))) := by
  let S := PowerSeries (Module.End R (FockSpace R))
  let u : Sˣ := Units.map PowerSeries.C.toMonoidHom (expPosVertexUnit x 0 (gLast g))
  have hu : (u : S) = PowerSeries.C (expPosVertex x 0 (gLast g)) := by
    simp [u, val_expPosVertexUnit]
  have huinv : (↑u⁻¹ : S) = PowerSeries.C (expPosVertex x (gLast g - 1) 1) := by
    change PowerSeries.C (((expPosVertexUnit x 0 (gLast g))⁻¹ : _).val) = _
    rw [val_inv_expPosVertexUnit, zero_add]
  have hprim : prodFin (mainPrimFactor x lam f) =
      prodFin (fun i : Fin r ↦ PowerSeries.C (expPosVertex x (f i) 1) *
        (PowerSeries.C (psiEnd ((lam i : ℤ) - ((i : ℤ) + 1))) *
          (↑(expNegBetaUnit R)⁻¹ : S)) *
        PowerSeries.C (expPosVertex x 0 (f i + 1))) *
        PowerSeries.C (expPosVertex x (fLast f) 1) := by
    have h1 : mainPrimFactor (R := R) x lam f = fun i ↦
        PowerSeries.C (expPosVertex x (f i) (fPrev f i + 1)) *
          (PowerSeries.C (psiEnd ((lam i : ℤ) - ((i : ℤ) + 1))) *
            (↑(expNegBetaUnit R)⁻¹ : S)) := by
      funext i; rw [mainPrimFactor_def, mul_assoc]
    rw [h1, prodFin_interval_telescope]
  have hdual : revProdFin (mainDualFactor x mu g) =
      PowerSeries.C (expPosVertex x 0 (gLast g)) *
        revProdFin (fun j : Fin r ↦
          PowerSeries.C (expPosVertex x (g j - 1) 1) *
            (PowerSeries.C (psiStarEnd ((mu j : ℤ) - ((j : ℤ) + 1))) *
              (expNegBetaUnit R : S)) *
            PowerSeries.C (expPosVertex x 0 (g j))) := by
    have h2 : mainDualFactor (R := R) x mu g = fun j ↦
        (PowerSeries.C (psiStarEnd ((mu j : ℤ) - ((j : ℤ) + 1))) *
          (expNegBetaUnit R : S)) * PowerSeries.C (expPosVertex x (gPrev g j - 1) (g j)) := by
      funext j; rw [mainDualFactor_def]
    rw [h2, revProdFin_interval_telescope]
  rw [mainFermionicVev_def, mainFermionicOp_def, hprim, hdual,
    ← mul_assoc (PowerSeries.C (expPosVertex x 0 (gLast g)) * revProdFin _),
    vevSeries_mul_expPosVertex_shiftedVacuum,
    mul_assoc (PowerSeries.C (expPosVertex x 0 (gLast g)))]
  let Q : Fin r → S := fun j ↦
    PowerSeries.C (expPosVertex x (g j - 1) 1) *
      (PowerSeries.C (psiStarEnd ((mu j : ℤ) - ((j : ℤ) + 1))) * (expNegBetaUnit R : S)) *
      PowerSeries.C (expPosVertex x 0 (g j))
  let P : Fin r → S := fun i ↦
    PowerSeries.C (expPosVertex x (f i) 1) *
      (PowerSeries.C (psiEnd ((lam i : ℤ) - ((i : ℤ) + 1))) * (↑(expNegBetaUnit R)⁻¹ : S)) *
      PowerSeries.C (expPosVertex x 0 (f i + 1))
  have hinsert : revProdFin Q * prodFin P =
      (revProdFin Q * (↑(expNegBetaUnit R ^ (-(r : ℤ))) : S)) *
        ((↑(expNegBetaUnit R ^ (r : ℤ)) : S) * prodFin P) := by
    rw [mul_assoc, ← mul_assoc (↑(expNegBetaUnit R ^ (-(r : ℤ))) : S), ← Units.val_mul,
      ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul]
  rw [show PowerSeries.C (expPosVertex x 0 (gLast g)) * (revProdFin Q * prodFin P) =
      (u : S) * ((revProdFin Q * (↑(expNegBetaUnit R ^ (-(r : ℤ))) : S)) *
        ((↑(expNegBetaUnit R ^ (r : ℤ)) : S) * prodFin P)) by rw [hu, hinsert]]
  rw [revProdFin_mul_zpow_neg (expNegBetaUnit R) Q, zpow_mul_prodFin (expNegBetaUnit R) P]
  have hAeq : (fun i : Fin r ↦
      (↑(expNegBetaUnit R ^ ((r : ℤ) - 1 - (i : ℕ))) : S) *
        ((expNegBetaUnit R : S) * P i) *
        (↑(expNegBetaUnit R ^ (-((r : ℤ) - 1 - (i : ℕ)))) : S)) =
      fun i : Fin r ↦ (↑(expNegBetaUnit R ^ ((r : ℤ) - 1 - (i : ℕ))) : S) *
        innerA x (f i) ((lam i : ℤ) - ((i : ℤ) + 1)) *
        (↑(expNegBetaUnit R ^ (-((r : ℤ) - 1 - (i : ℕ)))) : S) := by
    funext i; dsimp only [P]; rw [innerA_def, lhsGrothOp_def]; simp only [mul_assoc]
  have hBeq : (fun j : Fin r ↦
      (↑(expNegBetaUnit R ^ ((r : ℤ) - 1 - (j : ℕ))) : S) *
        (Q j * (↑(expNegBetaUnit R)⁻¹ : S)) *
        (↑(expNegBetaUnit R ^ (-((r : ℤ) - 1 - (j : ℕ)))) : S)) =
      fun j : Fin r ↦ (↑(expNegBetaUnit R ^ ((r : ℤ) - 1 - (j : ℕ))) : S) *
        innerB x (g j) ((mu j : ℤ) - ((j : ℤ) + 1)) *
        (↑(expNegBetaUnit R ^ (-((r : ℤ) - 1 - (j : ℕ)))) : S) := by
    funext j; dsimp only [Q]; rw [innerB_def]; simp only [mul_assoc]
  rw [hAeq, hBeq]
  have hconjB : conjB (R := R) x r mu g (gLast g) = fun j : Fin r ↦
      (u : S) * ((↑(expNegBetaUnit R ^ ((r : ℤ) - 1 - (j : ℕ))) : S) *
        innerB x (g j) ((mu j : ℤ) - ((j : ℤ) + 1)) *
        (↑(expNegBetaUnit R ^ (-((r : ℤ) - 1 - (j : ℕ)))) : S)) * (↑u⁻¹ : S) := by
    funext j; rw [conjB_def, hu, huinv]
  have hconjA : conjA (R := R) x r lam f (gLast g) = fun i : Fin r ↦
      (u : S) * ((↑(expNegBetaUnit R ^ ((r : ℤ) - 1 - (i : ℕ))) : S) *
        innerA x (f i) ((lam i : ℤ) - ((i : ℤ) + 1)) *
        (↑(expNegBetaUnit R ^ (-((r : ℤ) - 1 - (i : ℕ)))) : S)) * (↑u⁻¹ : S) := by
    funext i; rw [conjA_def, hu, huinv]
  rw [hconjB, hconjA, revProdFin_conj_units, prodFin_conj_units]
  have hcancel :
      (u : S) * revProdFin (fun j : Fin r ↦
          (↑(expNegBetaUnit R ^ ((r : ℤ) - 1 - (j : ℕ))) : S) *
            innerB x (g j) ((mu j : ℤ) - ((j : ℤ) + 1)) *
            (↑(expNegBetaUnit R ^ (-((r : ℤ) - 1 - (j : ℕ)))) : S)) * (↑u⁻¹ : S) *
        ((u : S) * prodFin (fun i : Fin r ↦
          (↑(expNegBetaUnit R ^ ((r : ℤ) - 1 - (i : ℕ))) : S) *
            innerA x (f i) ((lam i : ℤ) - ((i : ℤ) + 1)) *
            (↑(expNegBetaUnit R ^ (-((r : ℤ) - 1 - (i : ℕ)))) : S)) * (↑u⁻¹ : S)) =
      (u : S) * (revProdFin (fun j : Fin r ↦
          (↑(expNegBetaUnit R ^ ((r : ℤ) - 1 - (j : ℕ))) : S) *
            innerB x (g j) ((mu j : ℤ) - ((j : ℤ) + 1)) *
            (↑(expNegBetaUnit R ^ (-((r : ℤ) - 1 - (j : ℕ)))) : S)) *
        prodFin (fun i : Fin r ↦
          (↑(expNegBetaUnit R ^ ((r : ℤ) - 1 - (i : ℕ))) : S) *
            innerA x (f i) ((lam i : ℤ) - ((i : ℤ) + 1)) *
            (↑(expNegBetaUnit R ^ (-((r : ℤ) - 1 - (i : ℕ)))) : S))) * (↑u⁻¹ : S) := by
    let B' := revProdFin (fun j : Fin r ↦
      (↑(expNegBetaUnit R ^ ((r : ℤ) - 1 - (j : ℕ))) : S) *
        innerB x (g j) ((mu j : ℤ) - ((j : ℤ) + 1)) *
        (↑(expNegBetaUnit R ^ (-((r : ℤ) - 1 - (j : ℕ)))) : S))
    let A' := prodFin (fun i : Fin r ↦
      (↑(expNegBetaUnit R ^ ((r : ℤ) - 1 - (i : ℕ))) : S) *
        innerA x (f i) ((lam i : ℤ) - ((i : ℤ) + 1)) *
        (↑(expNegBetaUnit R ^ (-((r : ℤ) - 1 - (i : ℕ)))) : S))
    change (u : S) * B' * (↑u⁻¹ : S) * ((u : S) * A' * (↑u⁻¹ : S)) =
      (u : S) * (B' * A') * (↑u⁻¹ : S)
    calc
      (u : S) * B' * (↑u⁻¹ : S) * ((u : S) * A' * (↑u⁻¹ : S))
        = (u : S) * B' * ((↑u⁻¹ : S) * (u : S)) * A' * (↑u⁻¹ : S) := by simp only [mul_assoc]
      _ = (u : S) * (B' * A') * (↑u⁻¹ : S) := by
          rw [Units.inv_mul, mul_one]
          simp only [mul_assoc]
  rw [hcancel, huinv, vevSeries_mul_expPosVertex_shiftedVacuum]

end StepOne

end Papers.arxiv_2306_00304
