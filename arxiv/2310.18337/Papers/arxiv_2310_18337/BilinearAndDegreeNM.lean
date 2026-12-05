module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krassimira Vlachkova, "Testing tensor
   product B\'{e}zier surfaces for coincidence: A comprehensive solution", arXiv:2310.18337
   (v1), https://arxiv.org/abs/2310.18337. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18337.Monomials
public import Papers.arxiv_2310_18337.SameDegree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Bilinear Reparameterization, System `(k6)`, Lemma 2, and Mixed Degree `(n + m, m)`

Formalizes the bilinear reparameterization control-polygon construction, Proposition 1(ii) (`←`),
boundary equations `(e19)`, `(e019)`, `(e20)`, `(k16)`, `(e22)`, Lemma 2, system `(k6)`, and the
mixed-degree `(n + m, m)` case of Remark 2 from Section 2.2 of Krassimira Vlachkova, *Testing
tensor product Bézier surfaces for coincidence: A comprehensive solution* (`arXiv:2310.18337v1`),
over an arbitrary real vector space `E` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_18337.bilinearMonomialCoeff`,
  `Papers.arxiv_2310_18337.reparamTPBBilinear`,
  `Papers.arxiv_2310_18337.evalTPB_reparamTPBBilinear`,
  `Papers.arxiv_2310_18337.tpbLocus_reparamTPBBilinear`,
  `Papers.arxiv_2310_18337.bilinearReparam_eqOn_univ_of_Icc`,
  `Papers.arxiv_2310_18337.haveCoincidence_of_hasBilinearReparam`.
- `Papers.arxiv_2310_18337.quadEdgeVec`, `Papers.arxiv_2310_18337.quadEdgeVec_altSum`,
  `Papers.arxiv_2310_18337.quadBasePoint`,
  `Papers.arxiv_2310_18337.bdryDelta_eq_of_bilinearReparam`,
  `Papers.arxiv_2310_18337.collinear_tpbRho_bdryDelta_of_hasBilinearReparam`,
  `Papers.arxiv_2310_18337.bdryDelta1_eq_of_bilinearReparam`,
  `Papers.arxiv_2310_18337.BilinearSysK6`,
  `Papers.arxiv_2310_18337.bilinearSysK6_of_bilinearReparam`,
  `Papers.arxiv_2310_18337.bilinearSysK6_of_hasBilinearReparam`.
- `Papers.arxiv_2310_18337.mixedNMMonomialCoeff`,
  `Papers.arxiv_2310_18337.reparamTPBMixedNM`,
  `Papers.arxiv_2310_18337.evalTPB_reparamTPBMixedNM`,
  `Papers.arxiv_2310_18337.haveCoincidence_of_mixedNMReparam`.

## Source correspondence

- Proposition 1(ii) (`←`, lines 182–196): `haveCoincidence_of_hasBilinearReparam`.
- Equations `(e19)`–`(k16)`, Lemma 2, `(e22)`, `(k6)` (lines 418–499, 508–510):
  `bdryDelta_eq_of_bilinearReparam`, `collinear_tpbRho_bdryDelta_of_hasBilinearReparam`,
  `bdryDelta1_eq_of_bilinearReparam`, `BilinearSysK6`, `bilinearSysK6_of_bilinearReparam`.
- Remark 2 (lines 712–717): `reparamTPBMixedNM`, `evalTPB_reparamTPBMixedNM`,
  `haveCoincidence_of_mixedNMReparam`.

## Formalization Notes

- Proposition 1(ii) (`→`, lines 182–196): `HaveCoincidence` does not imply `HasBilinearReparam`
  even for irreducible surfaces of degrees `(n, m)` and `(n + m, n + m)`; only `←` holds.
- Lemma 2 proof (lines 442, 457): `IsIrreducibleTPB` does not imply `tpbRho p₁ ≠ 0` or
  `bdryDelta p₂ k ≠ 0`, though Lemma 2 (`Collinear`) holds unconditionally under
  `HasBilinearReparam`.
- Remark 2 (lines 712–717): for `S₁` of degree `(n, m)` and `S₂` of degree `(n + m, m)`, a
  bilinear reparameterization forces `u(s, t)` to be independent of `t`, and the `s = 0, 1`
  boundaries of `S₂` have degree `m`, so `(e20)` and `(k6)` fail in general.
-/

public section

namespace Papers.arxiv_2310_18337

open Finset

section BilinearReparam

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private noncomputable def bivarLinPoly (c00 c10 c01 c11 : ℝ) : Polynomial (Polynomial ℝ) :=
  Polynomial.C (Polynomial.C c00 + Polynomial.C c01 * Polynomial.X) +
    Polynomial.C (Polynomial.C c10 + Polynomial.C c11 * Polynomial.X) * Polynomial.X

private noncomputable def bivarEvalRingHom (s t : ℝ) : Polynomial (Polynomial ℝ) →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom t) s

private lemma bivarEvalRingHom_bivarLinPoly (c00 c10 c01 c11 s t : ℝ) :
    bivarEvalRingHom s t (bivarLinPoly c00 c10 c01 c11) =
      c00 + c10 * s + c01 * t + c11 * (s * t) := by
  simp only [bivarLinPoly, bivarEvalRingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.coe_evalRingHom,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

private lemma linPoly_natDegree_le (a b : ℝ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (by simp only [Polynomial.natDegree_C,
    Nat.zero_le]) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))

private def bivarDegBound (P : Polynomial (Polynomial ℝ)) (N M : ℕ) : Prop :=
  P.natDegree ≤ N ∧ ∀ k : ℕ, (P.coeff k).natDegree ≤ M

private lemma bivarDegBound_bivarLinPoly (c00 c10 c01 c11 : ℝ) :
    bivarDegBound (bivarLinPoly c00 c10 c01 c11) 1 1 := by
  refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le (by simp only [Polynomial.natDegree_C,
    Nat.zero_le]) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)),
    fun k ↦ ?_⟩
  rw [bivarLinPoly, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, mul_ite, mul_one, mul_zero]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
    (split_ifs; exacts [linPoly_natDegree_le _ _, by simp only [Polynomial.natDegree_zero,
      Nat.zero_le]])

private lemma bivarDegBound_bivarLinPoly_left (c00 c10 : ℝ) :
    bivarDegBound (bivarLinPoly c00 c10 0 0) 1 0 := by
  refine ⟨(bivarDegBound_bivarLinPoly c00 c10 0 0).1, fun k ↦ ?_⟩
  rw [bivarLinPoly, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X]
  simp only [map_zero, zero_mul, add_zero, mul_ite, mul_one, mul_zero]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
    (split_ifs <;> simp only [Polynomial.natDegree_C, Polynomial.natDegree_zero, le_rfl])

private lemma bivarDegBound_mul {P Q : Polynomial (Polynomial ℝ)} {N₁ M₁ N₂ M₂ : ℕ}
    (hP : bivarDegBound P N₁ M₁) (hQ : bivarDegBound Q N₂ M₂) :
    bivarDegBound (P * Q) (N₁ + N₂) (M₁ + M₂) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP.1 hQ.1), fun k ↦ ?_⟩
  rw [Polynomial.coeff_mul]
  exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun ab _ ↦
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hP.2 ab.1) (hQ.2 ab.2)))

private lemma bivarDegBound_pow {P : Polynomial (Polynomial ℝ)} {N M : ℕ}
    (hP : bivarDegBound P N M) (i : ℕ) : bivarDegBound (P ^ i) (i * N) (i * M) := by
  induction i with
  | zero => exact ⟨by simp, fun k ↦ by rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp⟩
  | succ i ih => rw [pow_succ, Nat.succ_mul, Nat.succ_mul]; exact bivarDegBound_mul ih hP

private lemma bivarDegBound_linMul {n m N₁ M₁ N₂ M₂ : ℕ} {U V : Polynomial (Polynomial ℝ)}
    (hU : bivarDegBound U N₁ M₁) (hV : bivarDegBound V N₂ M₂) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    bivarDegBound (U ^ i.1 * V ^ j.1) (n * N₁ + m * N₂) (n * M₁ + m * M₂) := by
  have hm := bivarDegBound_mul (bivarDegBound_pow hU i.1) (bivarDegBound_pow hV j.1)
  have hi := Nat.lt_succ_iff.mp i.isLt; have hj := Nat.lt_succ_iff.mp j.isLt
  exact ⟨hm.1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_right _ hj)),
    fun k ↦ (hm.2 k).trans (Nat.add_le_add (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_right _ hj))⟩

private lemma poly_eq_sum_fin {R : Type*} [Semiring R] (P : Polynomial R) {N : ℕ}
    (hN : P.natDegree ≤ N) :
    P = ∑ k : Fin (N + 1), Polynomial.C (P.coeff k.1) * Polynomial.X ^ k.1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.C (P.coeff k) * Polynomial.X ^ k)]
  exact (Polynomial.as_sum_range_C_mul_X_pow P).trans
    (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun k hk hnot ↦ by
      simp only [Finset.mem_range, not_lt] at hk hnot
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k)])

private lemma bivarEvalRingHom_eq_sum {P : Polynomial (Polynomial ℝ)} {N M : ℕ}
    (hP : bivarDegBound P N M) (s t : ℝ) :
    bivarEvalRingHom s t P =
      ∑ k : Fin (N + 1), ∑ l : Fin (M + 1), ((P.coeff k.1).coeff l.1) * (s ^ k.1 * t ^ l.1) := by
  conv_lhs => rw [poly_eq_sum_fin P hP.1, map_sum]
  simp only [map_mul, map_pow, bivarEvalRingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Polynomial.coe_evalRingHom]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : (P.coeff k.1).eval t = ∑ l : Fin (M + 1), (P.coeff k.1).coeff l.1 * t ^ l.1 := by
    conv_lhs => rw [poly_eq_sum_fin (P.coeff k.1) (hP.2 k.1)]
    rw [← Polynomial.coe_evalRingHom, map_sum]; simp [Polynomial.coe_evalRingHom]
  rw [hinner, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma evalTPB_bivar_eq_sum_monomial {n m N M : ℕ}
    (p₁ : Fin (n + 1) → Fin (m + 1) → E) (U V : Polynomial (Polynomial ℝ))
    (hUV : ∀ i : Fin (n + 1), ∀ j : Fin (m + 1), bivarDegBound (U ^ i.1 * V ^ j.1) N M)
    (u v : ℝ → ℝ → ℝ) (hu : ∀ s t, bivarEvalRingHom s t U = u s t)
    (hv : ∀ s t, bivarEvalRingHom s t V = v s t) (s t : ℝ) :
    evalTPB p₁ (u s t) (v s t) =
      ∑ k : Fin (N + 1), ∑ l : Fin (M + 1), (s ^ k.1 * t ^ l.1) •
        ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
          (((U ^ i.1 * V ^ j.1).coeff k.1).coeff l.1) • tpbMonomialCoeff p₁ i j := by
  rw [evalTPB_eq_sum_monomial]
  have hexp (i : Fin (n + 1)) (j : Fin (m + 1)) :
      (u s t ^ i.1 * v s t ^ j.1) • tpbMonomialCoeff p₁ i j =
        ∑ k : Fin (N + 1), ∑ l : Fin (M + 1), (s ^ k.1 * t ^ l.1) •
          ((((U ^ i.1 * V ^ j.1).coeff k.1).coeff l.1) • tpbMonomialCoeff p₁ i j) := by
    rw [show u s t ^ i.1 * v s t ^ j.1 = bivarEvalRingHom s t (U ^ i.1 * V ^ j.1) by
        rw [map_mul, map_pow, map_pow, hu, hv],
      bivarEvalRingHom_eq_sum (hUV i j) s t, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul, mul_comm]
  simp_rw [hexp]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.smul_sum]

/-- Monomial coefficients of `evalTPB p₁ (u(s, t)) (v(s, t))` in `(s, t)` for a bilinear
transformation `bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂`. -/
noncomputable def bilinearMonomialCoeff {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) (k l : Fin (n + m + 1)) : E :=
  let U := Polynomial.C (Polynomial.C a₁ + Polynomial.C (d₁ - a₁) * Polynomial.X) +
    Polynomial.C (Polynomial.C (b₁ - a₁) + Polynomial.C (a₁ - b₁ + c₁ - d₁) * Polynomial.X) *
      Polynomial.X
  let V := Polynomial.C (Polynomial.C a₂ + Polynomial.C (d₂ - a₂) * Polynomial.X) +
    Polynomial.C (Polynomial.C (b₂ - a₂) + Polynomial.C (a₂ - b₂ + c₂ - d₂) * Polynomial.X) *
      Polynomial.X
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    (((U ^ i.1 * V ^ j.1).coeff k.1).coeff l.1) • tpbMonomialCoeff p₁ i j

/-- Definitional unfolding of `bilinearMonomialCoeff`. -/
lemma bilinearMonomialCoeff_def {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    bilinearMonomialCoeff p₁ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ = fun k l ↦
      let U := Polynomial.C (Polynomial.C a₁ + Polynomial.C (d₁ - a₁) * Polynomial.X) +
        Polynomial.C (Polynomial.C (b₁ - a₁) +
          Polynomial.C (a₁ - b₁ + c₁ - d₁) * Polynomial.X) * Polynomial.X
      let V := Polynomial.C (Polynomial.C a₂ + Polynomial.C (d₂ - a₂) * Polynomial.X) +
        Polynomial.C (Polynomial.C (b₂ - a₂) +
          Polynomial.C (a₂ - b₂ + c₂ - d₂) * Polynomial.X) * Polynomial.X
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        (((U ^ i.1 * V ^ j.1).coeff k.1).coeff l.1) • tpbMonomialCoeff p₁ i j := by rfl

private lemma evalTPB_bilinear_eq_sum_monomial {n m : ℕ}
    (p₁ : Fin (n + 1) → Fin (m + 1) → E) (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t : ℝ) :
    let uv := bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t
    evalTPB p₁ uv.1 uv.2 =
      ∑ k : Fin (n + m + 1), ∑ l : Fin (n + m + 1),
        (s ^ k.1 * t ^ l.1) • bilinearMonomialCoeff p₁ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ k l := by
  dsimp only
  let U := bivarLinPoly a₁ (b₁ - a₁) (d₁ - a₁) (a₁ - b₁ + c₁ - d₁)
  let V := bivarLinPoly a₂ (b₂ - a₂) (d₂ - a₂) (a₂ - b₂ + c₂ - d₂)
  have hUV : ∀ i : Fin (n + 1), ∀ j : Fin (m + 1),
      bivarDegBound (U ^ i.1 * V ^ j.1) (n + m) (n + m) := fun i j ↦ by
    simpa only [mul_one] using bivarDegBound_linMul
      (bivarDegBound_bivarLinPoly a₁ (b₁ - a₁) (d₁ - a₁) (a₁ - b₁ + c₁ - d₁))
      (bivarDegBound_bivarLinPoly a₂ (b₂ - a₂) (d₂ - a₂) (a₂ - b₂ + c₂ - d₂)) i j
  exact evalTPB_bivar_eq_sum_monomial p₁ U V hUV
    (fun x y ↦ (bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ x y).1)
    (fun x y ↦ (bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ x y).2)
    (fun x y ↦ by rw [bivarEvalRingHom_bivarLinPoly, bilinearReparam_apply]; ring)
    (fun x y ↦ by rw [bivarEvalRingHom_bivarLinPoly, bilinearReparam_apply]; ring) s t

/-- Control polygon of degree `(n + m, n + m)` realizing the bilinear reparameterization
`evalTPB p₁ (bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t)`. -/
noncomputable def reparamTPBBilinear {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) : Fin (n + m + 1) → Fin (n + m + 1) → E :=
  monomialToTPB (bilinearMonomialCoeff p₁ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂)

/-- Definitional unfolding of `reparamTPBBilinear`. -/
lemma reparamTPBBilinear_def {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    reparamTPBBilinear p₁ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ =
      monomialToTPB (bilinearMonomialCoeff p₁ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂) := by rfl

/-- Evaluation of `reparamTPBBilinear` at `(s, t)`. -/
@[simp]
theorem evalTPB_reparamTPBBilinear {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t : ℝ) :
    evalTPB (reparamTPBBilinear p₁ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂) s t =
      let uv := bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t
      evalTPB p₁ uv.1 uv.2 := by
  rw [reparamTPBBilinear_def, evalTPB_monomialToTPB, evalTPB_bilinear_eq_sum_monomial]

/-- Locus of `reparamTPBBilinear` over `[0, 1]²`. -/
lemma tpbLocus_reparamTPBBilinear {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    tpbLocus (reparamTPBBilinear p₁ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂) =
      { x | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        let uv := bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t
        evalTPB p₁ uv.1 uv.2 = x } := by
  ext x; simp only [mem_tpbLocus_iff, evalTPB_reparamTPBBilinear, Set.mem_ofPred_eq]

/-- Pointwise agreement of `p₂` with a bilinear reparameterization of `p₁` on `[0, 1]²` extends
to all of `ℝ²`. -/
lemma bilinearReparam_eqOn_univ_of_Icc {n m : ℕ}
    {p₁ : Fin (n + 1) → Fin (m + 1) → E}
    {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E} {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let uv := bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t
      evalTPB p₂ s t = evalTPB p₁ uv.1 uv.2) :
    ∀ s t : ℝ, let uv := bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t
      evalTPB p₂ s t = evalTPB p₁ uv.1 uv.2 := by
  have hp : p₂ = reparamTPBBilinear p₁ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ :=
    (evalTPB_eq_iff _ _).mp fun s hs t ht ↦ by rw [evalTPB_reparamTPBBilinear]; exact h s hs t ht
  intro s t; rw [hp, evalTPB_reparamTPBBilinear]

end BilinearReparam

section Proposition1iiConverse

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma bilinear_convex_comb_mem_Icc (α β γ δ s t : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - s) * (1 - t) * α + (1 - s) * t * δ + s * t * γ + s * (1 - t) * β ∈
      Set.Icc (min α (min β (min γ δ))) (max α (max β (max γ δ))) := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2; have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  constructor <;> nlinarith [mul_nonneg h1s h1t, mul_nonneg h1s ht.1, mul_nonneg hs.1 ht.1,
    mul_nonneg hs.1 h1t, min_le_left α (min β (min γ δ)),
    (min_le_right α (min β (min γ δ))).trans (min_le_left β (min γ δ)),
    (min_le_right α (min β (min γ δ))).trans ((min_le_right β (min γ δ)).trans (min_le_left γ δ)),
    (min_le_right α (min β (min γ δ))).trans ((min_le_right β (min γ δ)).trans (min_le_right γ δ)),
    le_max_left α (max β (max γ δ)),
    (le_max_left β (max γ δ)).trans (le_max_right α (max β (max γ δ))),
    ((le_max_left γ δ).trans (le_max_right β (max γ δ))).trans (le_max_right α (max β (max γ δ))),
    ((le_max_right γ δ).trans (le_max_right β (max γ δ))).trans (le_max_right α (max β (max γ δ)))]

private lemma haveCoincidence_of_eval_box_range {n₁ m₁ n₂ m₂ : ℕ}
    {p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E} {p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E}
    (lo₁ hi₁ lo₂ hi₂ : ℝ)
    (hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ u ∈ Set.Icc lo₁ hi₁, ∃ v ∈ Set.Icc lo₂ hi₂, evalTPB p₁ u v = evalTPB p₂ s t) :
    HaveCoincidence p₁ p₂ := by
  let A := min 0 lo₁; let B := max 1 hi₁; let C := min 0 lo₂; let D := max 1 hi₂
  have hle₁ : A ≤ B := (min_le_left _ _).trans (zero_le_one.trans (le_max_left _ _))
  have hle₂ : C ≤ D := (min_le_left _ _).trans (zero_le_one.trans (le_max_left _ _))
  rw [haveCoincidence_iff]; refine ⟨n₁, m₁, reparamTPBAffine p₁ A B C D, ?_, ?_⟩
  · rintro x hx; rw [mem_tpbLocus_iff] at hx; rcases hx with ⟨u, hu, v, hv, rfl⟩
    rw [tpbLocus_reparamTPBAffine, min_eq_left hle₁, max_eq_right hle₁, min_eq_left hle₂,
      max_eq_right hle₂]
    exact ⟨u, ⟨(min_le_left _ _).trans hu.1, hu.2.trans (le_max_left _ _)⟩,
      v, ⟨(min_le_left _ _).trans hv.1, hv.2.trans (le_max_left _ _)⟩, rfl⟩
  · rintro x hx; rw [mem_tpbLocus_iff] at hx; rcases hx with ⟨s, hs, t, ht, rfl⟩
    rcases hsub s hs t ht with ⟨u, hu, v, hv, heq⟩
    rw [tpbLocus_reparamTPBAffine, min_eq_left hle₁, max_eq_right hle₁, min_eq_left hle₂,
      max_eq_right hle₂]
    exact ⟨u, ⟨(min_le_right _ _).trans hu.1, hu.2.trans (le_max_right _ _)⟩,
      v, ⟨(min_le_right _ _).trans hv.1, hv.2.trans (le_max_right _ _)⟩, heq⟩

/-- Proposition 1(ii) (`←`): a bilinear reparameterization `HasBilinearReparam p₁ p₂` witnesses
`HaveCoincidence p₁ p₂` via an enclosing affine bounding box on `[0, 1]²`. -/
theorem haveCoincidence_of_hasBilinearReparam {n₁ m₁ n₂ m₂ : ℕ}
    {p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E} {p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E}
    (h : HasBilinearReparam p₁ p₂) : HaveCoincidence p₁ p₂ := by
  rw [hasBilinearReparam_iff] at h; rcases h with ⟨a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂, heq⟩
  refine haveCoincidence_of_eval_box_range
    (min a₁ (min b₁ (min c₁ d₁))) (max a₁ (max b₁ (max c₁ d₁)))
    (min a₂ (min b₂ (min c₂ d₂))) (max a₂ (max b₂ (max c₂ d₂))) fun s hs t ht ↦ ?_
  have heq' := (heq s t).symm; rw [bilinearReparam_apply] at heq'
  exact ⟨_, bilinear_convex_comb_mem_Icc a₁ b₁ c₁ d₁ s t hs ht,
    _, bilinear_convex_comb_mem_Icc a₂ b₂ c₂ d₂ s t hs ht, heq'⟩

end Proposition1iiConverse

section BoundaryAndLemma2

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Edge difference vectors `(x_k, y_k)` (`k = 0..3` corresponding to `AB`, `AD`, `DC`, `BC`). -/
def quadEdgeVec (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) (k : Fin 4) : ℝ × ℝ :=
  match k with
  | ⟨0, _⟩ => (b₁ - a₁, b₂ - a₂)
  | ⟨1, _⟩ => (d₁ - a₁, d₂ - a₂)
  | ⟨2, _⟩ => (c₁ - d₁, c₂ - d₂)
  | ⟨3, _⟩ => (c₁ - b₁, c₂ - b₂)

@[simp] lemma quadEdgeVec_zero (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ 0 = (b₁ - a₁, b₂ - a₂) := by rfl
@[simp] lemma quadEdgeVec_one (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ 1 = (d₁ - a₁, d₂ - a₂) := by rfl
@[simp] lemma quadEdgeVec_two (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ 2 = (c₁ - d₁, c₂ - d₂) := by rfl
@[simp] lemma quadEdgeVec_three (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ 3 = (c₁ - b₁, c₂ - b₂) := by rfl

/-- Compatibility identity `(e30)` satisfied by the four quadrilateral edge difference vectors. -/
lemma quadEdgeVec_altSum (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    (quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ 0).1 - (quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ 1).1 -
      (quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ 2).1 +
      (quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ 3).1 = 0 ∧
    (quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ 0).2 - (quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ 1).2 -
      (quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ 2).2 +
      (quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ 3).2 = 0 := by
  simp only [quadEdgeVec_zero, quadEdgeVec_one, quadEdgeVec_two, quadEdgeVec_three]
  constructor <;> ring

/-- Base vertex `(u₀, v₀)` (`A`, `A`, `D`, `B`) for boundary edge `k : Fin 4` of `ABCD`. -/
def quadBasePoint (a₁ a₂ b₁ b₂ d₁ d₂ : ℝ) (k : Fin 4) : ℝ × ℝ :=
  match k with
  | ⟨0, _⟩ => (a₁, a₂)
  | ⟨1, _⟩ => (a₁, a₂)
  | ⟨2, _⟩ => (d₁, d₂)
  | ⟨3, _⟩ => (b₁, b₂)

@[simp] lemma quadBasePoint_zero (a₁ a₂ b₁ b₂ d₁ d₂ : ℝ) :
    quadBasePoint a₁ a₂ b₁ b₂ d₁ d₂ 0 = (a₁, a₂) := by rfl
@[simp] lemma quadBasePoint_one (a₁ a₂ b₁ b₂ d₁ d₂ : ℝ) :
    quadBasePoint a₁ a₂ b₁ b₂ d₁ d₂ 1 = (a₁, a₂) := by rfl
@[simp] lemma quadBasePoint_two (a₁ a₂ b₁ b₂ d₁ d₂ : ℝ) :
    quadBasePoint a₁ a₂ b₁ b₂ d₁ d₂ 2 = (d₁, d₂) := by rfl
@[simp] lemma quadBasePoint_three (a₁ a₂ b₁ b₂ d₁ d₂ : ℝ) :
    quadBasePoint a₁ a₂ b₁ b₂ d₁ d₂ 3 = (b₁, b₂) := by rfl

private def bdryCurve {N : ℕ} (p₂ : Fin (N + 1) → Fin (N + 1) → E) (k : Fin 4) :
    Fin (N + 1) → E :=
  match k with
  | ⟨0, _⟩ => fun i ↦ p₂ i 0
  | ⟨1, _⟩ => fun i ↦ p₂ 0 i
  | ⟨2, _⟩ => fun i ↦ p₂ i (Fin.last N)
  | ⟨3, _⟩ => fun i ↦ p₂ (Fin.last N) i

private lemma eval_bdryCurve_of_bilinearReparam {n m : ℕ}
    {p₁ : Fin (n + 1) → Fin (m + 1) → E}
    {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E} {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ}
    (h : ∀ s t : ℝ, let uv := bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t
      evalTPB p₂ s t = evalTPB p₁ uv.1 uv.2) (k : Fin 4) (r : ℝ) :
    let uv := quadBasePoint a₁ a₂ b₁ b₂ d₁ d₂ k
    let xy := quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ k
    Bezier.evalCurve (n + m) (bdryCurve p₂ k) r =
      evalTPB p₁ (uv.1 + r * xy.1) (uv.2 + r * xy.2) := by
  fin_cases k
  · have he := h r 0; rw [evalTPB_zero_right, bilinearReparam_apply] at he
    dsimp [bdryCurve, quadBasePoint, quadEdgeVec]; rw [he]; congr 1 <;> ring
  · have he := h 0 r; rw [evalTPB_zero_left, bilinearReparam_apply] at he
    dsimp [bdryCurve, quadBasePoint, quadEdgeVec]; rw [he]; congr 1 <;> ring
  · have he := h r 1; rw [evalTPB_one_right, bilinearReparam_apply] at he
    dsimp [bdryCurve, quadBasePoint, quadEdgeVec]; rw [he]; congr 1 <;> ring
  · have he := h 1 r; rw [evalTPB_one_left, bilinearReparam_apply] at he
    dsimp [bdryCurve, quadBasePoint, quadEdgeVec]; rw [he]; congr 1 <;> ring

private noncomputable def linePoly (a b : ℝ) : Polynomial ℝ :=
  Polynomial.C a + Polynomial.C b * Polynomial.X

private lemma linePoly_pow_natDegree_le (a b : ℝ) (k : ℕ) : ((linePoly a b) ^ k).natDegree ≤ k :=
  Polynomial.natDegree_pow_le.trans (by
    have h1 : (linePoly a b).natDegree ≤ 1 := linPoly_natDegree_le a b; nlinarith)

private lemma linePoly_pow_coeff_self (a b : ℝ) (k : ℕ) : ((linePoly a b) ^ k).coeff k = b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]; nth_rw 2 [linePoly]
    rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_C, Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_succ_of_le (linePoly_pow_natDegree_le a b k)), zero_mul, zero_add, ih, pow_succ]

private lemma linePoly_pow_coeff_pred (a b : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((linePoly a b) ^ k).coeff (k - 1) = (k : ℝ) * a * b ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [linePoly]
    | succ k =>
      have ih' := ih (by omega); rw [Nat.add_sub_cancel] at ih' ⊢
      rw [pow_succ]; nth_rw 2 [linePoly]
      rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
        Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, linePoly_pow_coeff_self, ih', pow_succ]
      simp only [Nat.cast_add, Nat.cast_one]; ring

private lemma coeff_mul_add_top {P Q : Polynomial ℝ} {a b : ℕ}
    (hP : P.natDegree ≤ a) (hQ : Q.natDegree ≤ b) :
    (P * Q).coeff (a + b) = P.coeff a * Q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : p.1 ≤ a
    · have hp2 : b < p.2 := by by_contra hle; exact hne (Prod.ext (by omega) (by omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hp2), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt (Nat.lt_of_not_ge hp1)), zero_mul]
  · exact fun h ↦ absurd (by simp : (a, b) ∈ Finset.antidiagonal (a + b)) h

private lemma coeff_mul_add_pred_eq {P Q : Polynomial ℝ} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hP : P.natDegree ≤ a) (hQ : Q.natDegree ≤ b) :
    (P * Q).coeff (a + b - 1) = P.coeff a * Q.coeff (b - 1) + P.coeff (a - 1) * Q.coeff b := by
  rw [Polynomial.coeff_mul]
  have hsub : ({(a, b - 1), (a - 1, b)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (a + b - 1) := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_antidiagonal] at hp ⊢
    rcases hp with rfl | rfl <;> omega
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_pair fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega
  · intro p hp hpnot; rw [Finset.mem_antidiagonal] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpnot
    by_cases hp1 : p.1 ≤ a
    · by_cases hp2 : p.2 ≤ b
      · have : p.1 ≠ a := fun h ↦ hpnot.1 (Prod.ext h (by omega))
        have : p.2 ≠ b := fun h ↦ hpnot.2 (Prod.ext (by omega) h); omega
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.trans_lt (Nat.lt_of_not_ge hp2)), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt (Nat.lt_of_not_ge hp1)), zero_mul]

private lemma curveMonomialCoeff_of_eval_line {n m : ℕ}
    {p₁ : Fin (n + 1) → Fin (m + 1) → E} {c : Fin (n + m + 1) → E} {u₀ v₀ x y : ℝ}
    (h : ∀ r : ℝ, Bezier.evalCurve (n + m) c r = evalTPB p₁ (u₀ + r * x) (v₀ + r * y))
    (k : Fin (n + m + 1)) :
    curveMonomialCoeff c k = ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      ((linePoly u₀ x ^ i.1 * linePoly v₀ y ^ j.1).coeff k.1) • tpbMonomialCoeff p₁ i j := by
  let U : Polynomial (Polynomial ℝ) := (linePoly u₀ x).map Polynomial.C
  let V : Polynomial (Polynomial ℝ) := (linePoly v₀ y).map Polynomial.C
  have hmap (i : Fin (n + 1)) (j : Fin (m + 1)) :
      U ^ i.1 * V ^ j.1 = (linePoly u₀ x ^ i.1 * linePoly v₀ y ^ j.1).map Polynomial.C := by
    simp [U, V, Polynomial.map_mul, Polynomial.map_pow]
  have hdeg : ∀ i : Fin (n + 1), ∀ j : Fin (m + 1),
      bivarDegBound (U ^ i.1 * V ^ j.1) (n + m) 0 := fun i j ↦ by
    rw [hmap i j]
    refine ⟨Polynomial.natDegree_map_le.trans (Polynomial.natDegree_mul_le.trans ?_),
      fun r ↦ by rw [Polynomial.coeff_map]; simp only [Polynomial.natDegree_C, le_rfl]⟩
    have := linePoly_pow_natDegree_le u₀ x i.1; have := linePoly_pow_natDegree_le v₀ y j.1
    have := i.isLt; have := j.isLt; omega
  have hu : ∀ s t : ℝ, bivarEvalRingHom s t U = u₀ + s * x := fun s t ↦ by
    simp [bivarEvalRingHom, U, linePoly, Polynomial.coe_evalRingHom]; ring
  have hv : ∀ s t : ℝ, bivarEvalRingHom s t V = v₀ + s * y := fun s t ↦ by
    simp [bivarEvalRingHom, V, linePoly, Polynomial.coe_evalRingHom]; ring
  let w : Fin (n + m + 1) → E := fun k' ↦ ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    ((linePoly u₀ x ^ i.1 * linePoly v₀ y ^ j.1).coeff k'.1) • tpbMonomialCoeff p₁ i j
  have h1 (g : Fin (0 + 1) → E) : (∑ l, g l) = g 0 := Fin.sum_univ_one g
  have hzero : ∀ r : ℝ,
      ∑ k' : Fin (n + m + 1), (r ^ k'.1) • (curveMonomialCoeff c k' - w k') = 0 := fun r ↦ by
    simp_rw [smul_sub, Finset.sum_sub_distrib, sub_eq_zero, ← evalCurve_eq_sum_monomial, h r]
    rw [evalTPB_bivar_eq_sum_monomial p₁ U V hdeg
      (fun s _ ↦ u₀ + s * x) (fun s _ ↦ v₀ + s * y) hu hv r 0]
    simp_rw [h1]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
    simp only [Fin.val_zero, pow_zero, mul_one]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hmap i j, Polynomial.coeff_map, Polynomial.coeff_C_zero]
  exact sub_eq_zero.mp (eq_zero_of_sum_pow_eq_zero_forall _ hzero k)

private lemma linePoly_mul_coeff_eq_zero_of_lt {u₀ x v₀ y : ℝ} {i j d : ℕ} (hij : i + j < d) :
    (linePoly u₀ x ^ i * linePoly v₀ y ^ j).coeff d = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (Polynomial.natDegree_mul_le.trans_lt (by
    have := linePoly_pow_natDegree_le u₀ x i; have := linePoly_pow_natDegree_le v₀ y j; omega))

private lemma curveDelta_eq_of_eval_line {n m : ℕ}
    {p₁ : Fin (n + 1) → Fin (m + 1) → E} {c : Fin (n + m + 1) → E} {u₀ v₀ x y : ℝ}
    (h : ∀ r : ℝ, Bezier.evalCurve (n + m) c r = evalTPB p₁ (u₀ + r * x) (v₀ + r * y)) :
    curveDelta c = (x ^ n * y ^ m) • tpbRho p₁ := by
  rw [← curveMonomialCoeff_last, curveMonomialCoeff_of_eval_line h ⟨n + m, Nat.lt_succ_self _⟩,
    Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
  · rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
    · rw [tpbMonomialCoeff_last_last, coeff_mul_add_top (linePoly_pow_natDegree_le u₀ x n)
        (linePoly_pow_natDegree_le v₀ y m), linePoly_pow_coeff_self, linePoly_pow_coeff_self]
    · exact fun j _ hj ↦ by
        have := j.isLt; have : j.1 ≠ m := fun h' ↦ hj (Fin.ext h')
        dsimp only; rw [linePoly_mul_coeff_eq_zero_of_lt (by omega), zero_smul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · exact fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      have := i.isLt; have := j.isLt; have : i.1 ≠ n := fun h' ↦ hi (Fin.ext h')
      dsimp only; rw [linePoly_mul_coeff_eq_zero_of_lt (by omega), zero_smul]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

private lemma curveDelta1_eq_of_eval_line {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p₁ : Fin (n + 1) → Fin (m + 1) → E} {c : Fin (n + m + 1) → E} {u₀ v₀ x y : ℝ}
    (h : ∀ r : ℝ, Bezier.evalCurve (n + m) c r = evalTPB p₁ (u₀ + r * x) (v₀ + r * y)) :
    curveDelta1 c = (x ^ (n - 1) * y ^ (m - 1)) •
      ((n : ℝ) • (y • tpbRho10 p₁) + (m : ℝ) • (x • tpbRho01 p₁) +
        ((n : ℝ) * u₀ * y + (m : ℝ) * v₀ * x) • tpbRho p₁) := by
  rw [← curveMonomialCoeff_pred (by omega : 1 ≤ n + m),
    curveMonomialCoeff_of_eval_line h ⟨n + m - 1, by omega⟩]
  let nF : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩; let nP : Fin (n + 1) := ⟨n - 1, by omega⟩
  let mF : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩; let mP : Fin (m + 1) := ⟨m - 1, by omega⟩
  let T (i : Fin (n + 1)) (j : Fin (m + 1)) : E :=
    ((linePoly u₀ x ^ i.1 * linePoly v₀ y ^ j.1).coeff (n + m - 1)) • tpbMonomialCoeff p₁ i j
  have hT0 (i : Fin (n + 1)) (j : Fin (m + 1)) (hlt : i.1 + j.1 < n + m - 1) : T i j = 0 := by
    dsimp only [T]; rw [linePoly_mul_coeff_eq_zero_of_lt hlt, zero_smul]
  have houter : ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), T i j = T nF mF + T nF mP + T nP mF := by
    rw [← Finset.sum_subset (Finset.subset_univ {nF, nP})]; rotate_left
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ hT0 i j ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have := i.isLt; have := j.isLt; have : i.1 ≠ n := fun h' ↦ hi.1 (Fin.ext h')
      have : i.1 ≠ n - 1 := fun h' ↦ hi.2 (Fin.ext h'); omega
    rw [Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp [nF, nP] at this; omega),
      ← Finset.sum_subset (Finset.subset_univ {mF, mP})]; rotate_left
    · intro j _ hj; refine hT0 nF j ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have := j.isLt; have : j.1 ≠ m := fun h' ↦ hj.1 (Fin.ext h')
      have : j.1 ≠ m - 1 := fun h' ↦ hj.2 (Fin.ext h'); dsimp [nF]; omega
    rw [Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp [mF, mP] at this; omega)]
    congr 1; refine Finset.sum_eq_single mF (fun j _ hj ↦ hT0 nP j ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)
    have := j.isLt; have : j.1 ≠ m := fun h' ↦ hj (Fin.ext h'); dsimp [nP]; omega
  have hx : x ^ n = x ^ (n - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have hy : y ^ m = y ^ (m - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel hm]
  have hnm : (linePoly u₀ x ^ n * linePoly v₀ y ^ m).coeff (n + m - 1) =
      x ^ (n - 1) * y ^ (m - 1) * ((n : ℝ) * u₀ * y + (m : ℝ) * v₀ * x) := by
    rw [coeff_mul_add_pred_eq hn hm (linePoly_pow_natDegree_le u₀ x n)
        (linePoly_pow_natDegree_le v₀ y m), linePoly_pow_coeff_self,
      linePoly_pow_coeff_pred v₀ y hm, linePoly_pow_coeff_pred u₀ x hn,
      linePoly_pow_coeff_self, hx, hy]; ring
  have hnmp : (linePoly u₀ x ^ n * linePoly v₀ y ^ (m - 1)).coeff (n + m - 1) =
      x ^ n * y ^ (m - 1) := by
    rw [show n + m - 1 = n + (m - 1) by omega, coeff_mul_add_top (linePoly_pow_natDegree_le u₀ x n)
      (linePoly_pow_natDegree_le v₀ y (m - 1)), linePoly_pow_coeff_self, linePoly_pow_coeff_self]
  have hnpm : (linePoly u₀ x ^ (n - 1) * linePoly v₀ y ^ m).coeff (n + m - 1) =
      x ^ (n - 1) * y ^ m := by
    rw [show n + m - 1 = (n - 1) + m by omega, coeff_mul_add_top
      (linePoly_pow_natDegree_le u₀ x (n - 1)) (linePoly_pow_natDegree_le v₀ y m),
      linePoly_pow_coeff_self, linePoly_pow_coeff_self]
  rw [houter]; dsimp only [T, nF, nP, mF, mP]
  rw [hnm, hnmp, hnpm, tpbMonomialCoeff_last_last,
    tpbMonomialCoeff_last_pred hm, tpbMonomialCoeff_pred_last hn, hx, hy]
  simp only [smul_add, smul_smul]; module

/-- Boundary equations `(e19)`, `(e019)`, `(e20)`, `(k16)`: each boundary difference
`bdryDelta p₂ k` is a scalar multiple of `tpbRho p₁` under bilinear reparameterization. -/
theorem bdryDelta_eq_of_bilinearReparam {n m : ℕ}
    {p₁ : Fin (n + 1) → Fin (m + 1) → E}
    {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E} {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ}
    (h : ∀ s t : ℝ, let uv := bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t
      evalTPB p₂ s t = evalTPB p₁ uv.1 uv.2) (k : Fin 4) :
    let xy := quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ k
    bdryDelta p₂ k = (xy.1 ^ n * xy.2 ^ m) • tpbRho p₁ := by
  have hδ : bdryDelta p₂ k = curveDelta (bdryCurve p₂ k) := by
    fin_cases k; exacts [bdryDelta_zero p₂, bdryDelta_one p₂, bdryDelta_two p₂, bdryDelta_three p₂]
  rw [hδ]; exact curveDelta_eq_of_eval_line (eval_bdryCurve_of_bilinearReparam h k)

/-- Lemma 2: under `HasBilinearReparam p₁ p₂`, the five vectors `tpbRho p₁` and `bdryDelta p₂ k`
(`k = 0..3`) are collinear (all scalar multiples of `tpbRho p₁`). -/
theorem collinear_tpbRho_bdryDelta_of_hasBilinearReparam {n m : ℕ}
    {p₁ : Fin (n + 1) → Fin (m + 1) → E}
    {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E} (h : HasBilinearReparam p₁ p₂) :
    Collinear ℝ ({0, tpbRho p₁, bdryDelta p₂ 0, bdryDelta p₂ 1,
      bdryDelta p₂ 2, bdryDelta p₂ 3} : Set E) := by
  rw [hasBilinearReparam_iff] at h; rcases h with ⟨a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂, heq⟩
  rw [collinear_iff_of_mem (by simp : (0 : E) ∈ ({0, tpbRho p₁, bdryDelta p₂ 0,
    bdryDelta p₂ 1, bdryDelta p₂ 2, bdryDelta p₂ 3} : Set E))]
  refine ⟨tpbRho p₁, fun v hv ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add, add_zero] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, (zero_smul ℝ _).symm⟩
  · exact ⟨1, (one_smul ℝ _).symm⟩
  all_goals exact ⟨_, bdryDelta_eq_of_bilinearReparam heq _⟩

/-- Boundary sub-top equations `(e22)` for all `k : Fin 4` under bilinear reparameterization
(`1 ≤ n`, `1 ≤ m`). -/
theorem bdryDelta1_eq_of_bilinearReparam {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p₁ : Fin (n + 1) → Fin (m + 1) → E}
    {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E} {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ}
    (h : ∀ s t : ℝ, let uv := bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t
      evalTPB p₂ s t = evalTPB p₁ uv.1 uv.2) (k : Fin 4) :
    let uv := quadBasePoint a₁ a₂ b₁ b₂ d₁ d₂ k
    let xy := quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ k
    (xy.1 ^ (n - 1) * xy.2 ^ (m - 1)) •
      ((n : ℝ) • (xy.2 • tpbRho10 p₁) + (m : ℝ) • (xy.1 • tpbRho01 p₁) +
        ((n : ℝ) * uv.1 * xy.2 + (m : ℝ) * uv.2 * xy.1) • tpbRho p₁) = bdryDelta1 p₂ k := by
  have hδ : bdryDelta1 p₂ k = curveDelta1 (bdryCurve p₂ k) := by
    fin_cases k
    exacts [bdryDelta1_zero p₂, bdryDelta1_one p₂, bdryDelta1_two p₂, bdryDelta1_three p₂]
  rw [hδ]; exact (curveDelta1_eq_of_eval_line hn hm (eval_bdryCurve_of_bilinearReparam h k)).symm

/-- Nonlinear algebraic system `(k6)` for coincidence of degree-`(n, m)` surface `p₁` and
degree-`(n + m, n + m)` surface `p₂`, encoding `δ_k = κ_k • ρ`, the four boundary equations
`(e22)`/`(k6)`, and `κ_k = x_k ^ n * y_k ^ m` for `k = 0..3`. -/
def BilinearSysK6 {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E)
    (κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) : Prop :=
  (∀ k : Fin 4, bdryDelta p₂ k = (![κ₁, κ₂, κ₃, κ₄] k) • tpbRho p₁) ∧
  (∀ k : Fin 4,
    let uv := quadBasePoint a₁ a₂ b₁ b₂ d₁ d₂ k; let xy := quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ k
    (xy.1 ^ (n - 1) * xy.2 ^ (m - 1)) •
      ((n : ℝ) • (xy.2 • tpbRho10 p₁) + (m : ℝ) • (xy.1 • tpbRho01 p₁) +
        ((n : ℝ) * uv.1 * xy.2 + (m : ℝ) * uv.2 * xy.1) • tpbRho p₁) = bdryDelta1 p₂ k) ∧
  (∀ k : Fin 4, let xy := quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ k
    ![κ₁, κ₂, κ₃, κ₄] k = xy.1 ^ n * xy.2 ^ m)

/-- Characterization of `BilinearSysK6`. -/
lemma bilinearSysK6_iff {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E)
    (κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ ↔
      (∀ k : Fin 4, bdryDelta p₂ k = (![κ₁, κ₂, κ₃, κ₄] k) • tpbRho p₁) ∧
      (∀ k : Fin 4,
        let uv := quadBasePoint a₁ a₂ b₁ b₂ d₁ d₂ k
        let xy := quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ k
        (xy.1 ^ (n - 1) * xy.2 ^ (m - 1)) •
          ((n : ℝ) • (xy.2 • tpbRho10 p₁) + (m : ℝ) • (xy.1 • tpbRho01 p₁) +
            ((n : ℝ) * uv.1 * xy.2 + (m : ℝ) * uv.2 * xy.1) • tpbRho p₁) = bdryDelta1 p₂ k) ∧
      (∀ k : Fin 4, let xy := quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ k
        ![κ₁, κ₂, κ₃, κ₄] k = xy.1 ^ n * xy.2 ^ m) := by rfl

/-- Parameters of a bilinear reparameterization solve `BilinearSysK6` (`1 ≤ n`, `1 ≤ m`). -/
theorem bilinearSysK6_of_bilinearReparam {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p₁ : Fin (n + 1) → Fin (m + 1) → E}
    {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E} {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ}
    (h : ∀ s t : ℝ, let uv := bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t
      evalTPB p₂ s t = evalTPB p₁ uv.1 uv.2) :
    BilinearSysK6 p₁ p₂
      ((b₁ - a₁) ^ n * (b₂ - a₂) ^ m) ((d₁ - a₁) ^ n * (d₂ - a₂) ^ m)
      ((c₁ - d₁) ^ n * (c₂ - d₂) ^ m) ((c₁ - b₁) ^ n * (c₂ - b₂) ^ m)
      a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ := by
  refine ⟨fun k ↦ ?_, fun k ↦ bdryDelta1_eq_of_bilinearReparam hn hm h k, fun k ↦ ?_⟩
  · fin_cases k <;> exact bdryDelta_eq_of_bilinearReparam h _
  · fin_cases k <;> rfl

/-- Existence of a solution to `BilinearSysK6` from `HasBilinearReparam` (`1 ≤ n`, `1 ≤ m`). -/
theorem bilinearSysK6_of_hasBilinearReparam {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p₁ : Fin (n + 1) → Fin (m + 1) → E}
    {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E} (h : HasBilinearReparam p₁ p₂) :
    ∃ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ,
      BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ := by
  rw [hasBilinearReparam_iff] at h; rcases h with ⟨a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂, heq⟩
  exact ⟨_, _, _, _, a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂, bilinearSysK6_of_bilinearReparam hn hm heq⟩

end BoundaryAndLemma2

section Remark2MixedNM

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Monomial coefficients of `evalTPB p₁ ((1 - s) * a₁ + s * b₁) v(s, t)` of bidegree at most
`(n + m, m)`, where `v` is bilinear (`Remark 2`). -/
noncomputable def mixedNMMonomialCoeff {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a₁ b₁ a₂ b₂ c₂ d₂ : ℝ) (k : Fin (n + m + 1)) (l : Fin (m + 1)) : E :=
  let U := Polynomial.C (Polynomial.C a₁) + Polynomial.C (Polynomial.C (b₁ - a₁)) * Polynomial.X
  let V := Polynomial.C (Polynomial.C a₂ + Polynomial.C (d₂ - a₂) * Polynomial.X) +
    Polynomial.C (Polynomial.C (b₂ - a₂) + Polynomial.C (a₂ - b₂ + c₂ - d₂) * Polynomial.X) *
      Polynomial.X
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    (((U ^ i.1 * V ^ j.1).coeff k.1).coeff l.1) • tpbMonomialCoeff p₁ i j

/-- Definitional unfolding of `mixedNMMonomialCoeff`. -/
lemma mixedNMMonomialCoeff_def {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a₁ b₁ a₂ b₂ c₂ d₂ : ℝ) :
    mixedNMMonomialCoeff p₁ a₁ b₁ a₂ b₂ c₂ d₂ = fun k l ↦
      let U := Polynomial.C (Polynomial.C a₁) + Polynomial.C (Polynomial.C (b₁ - a₁)) * Polynomial.X
      let V := Polynomial.C (Polynomial.C a₂ + Polynomial.C (d₂ - a₂) * Polynomial.X) +
        Polynomial.C (Polynomial.C (b₂ - a₂) +
          Polynomial.C (a₂ - b₂ + c₂ - d₂) * Polynomial.X) * Polynomial.X
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        (((U ^ i.1 * V ^ j.1).coeff k.1).coeff l.1) • tpbMonomialCoeff p₁ i j := by rfl

private lemma evalTPB_mixedNM_eq_sum_monomial {n m : ℕ}
    (p₁ : Fin (n + 1) → Fin (m + 1) → E) (a₁ b₁ a₂ b₂ c₂ d₂ s t : ℝ) :
    evalTPB p₁ ((1 - s) * a₁ + s * b₁)
      ((1 - s) * (1 - t) * a₂ + (1 - s) * t * d₂ + s * t * c₂ + s * (1 - t) * b₂) =
      ∑ k : Fin (n + m + 1), ∑ l : Fin (m + 1),
        (s ^ k.1 * t ^ l.1) • mixedNMMonomialCoeff p₁ a₁ b₁ a₂ b₂ c₂ d₂ k l := by
  let U := bivarLinPoly a₁ (b₁ - a₁) 0 0
  let V := bivarLinPoly a₂ (b₂ - a₂) (d₂ - a₂) (a₂ - b₂ + c₂ - d₂)
  have hUV : ∀ i : Fin (n + 1), ∀ j : Fin (m + 1),
      bivarDegBound (U ^ i.1 * V ^ j.1) (n + m) m := fun i j ↦ by
    simpa only [mul_one, mul_zero, zero_add] using bivarDegBound_linMul
      (bivarDegBound_bivarLinPoly_left a₁ (b₁ - a₁))
      (bivarDegBound_bivarLinPoly a₂ (b₂ - a₂) (d₂ - a₂) (a₂ - b₂ + c₂ - d₂)) i j
  have hUeq : U = Polynomial.C (Polynomial.C a₁) +
      Polynomial.C (Polynomial.C (b₁ - a₁)) * Polynomial.X := by simp [U, bivarLinPoly]
  have hev := evalTPB_bivar_eq_sum_monomial p₁ U V hUV (fun x _ ↦ (1 - x) * a₁ + x * b₁)
    (fun x y ↦ (1 - x) * (1 - y) * a₂ + (1 - x) * y * d₂ + x * y * c₂ + x * (1 - y) * b₂)
    (fun x y ↦ by rw [bivarEvalRingHom_bivarLinPoly]; ring)
    (fun x y ↦ by rw [bivarEvalRingHom_bivarLinPoly]; ring) s t
  refine hev.trans (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [mixedNMMonomialCoeff_def]; dsimp only; rw [← hUeq]; rfl

/-- Degree-`(n + m, m)` control polygon realizing a mixed bilinear reparameterization where `u`
depends linearly on `s` and `v` is bilinear in `(s, t)` (`Remark 2`). -/
noncomputable def reparamTPBMixedNM {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a₁ b₁ a₂ b₂ c₂ d₂ : ℝ) : Fin (n + m + 1) → Fin (m + 1) → E :=
  monomialToTPB (mixedNMMonomialCoeff p₁ a₁ b₁ a₂ b₂ c₂ d₂)

/-- Definitional unfolding of `reparamTPBMixedNM`. -/
lemma reparamTPBMixedNM_def {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a₁ b₁ a₂ b₂ c₂ d₂ : ℝ) :
    reparamTPBMixedNM p₁ a₁ b₁ a₂ b₂ c₂ d₂ =
      monomialToTPB (mixedNMMonomialCoeff p₁ a₁ b₁ a₂ b₂ c₂ d₂) := by rfl

/-- Evaluation of `reparamTPBMixedNM` at `(s, t)`. -/
@[simp]
theorem evalTPB_reparamTPBMixedNM {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a₁ b₁ a₂ b₂ c₂ d₂ s t : ℝ) :
    evalTPB (reparamTPBMixedNM p₁ a₁ b₁ a₂ b₂ c₂ d₂) s t =
      evalTPB p₁ ((1 - s) * a₁ + s * b₁)
        ((1 - s) * (1 - t) * a₂ + (1 - s) * t * d₂ + s * t * c₂ + s * (1 - t) * b₂) := by
  rw [reparamTPBMixedNM_def, evalTPB_monomialToTPB, evalTPB_mixedNM_eq_sum_monomial]

/-- Soundness of coincidence for the mixed-degree `(n + m, m)` reparameterization (`Remark 2`). -/
theorem haveCoincidence_of_mixedNMReparam {n m : ℕ}
    {p₁ : Fin (n + 1) → Fin (m + 1) → E} {p₂ : Fin (n + m + 1) → Fin (m + 1) → E}
    (h : ∃ a₁ b₁ a₂ b₂ c₂ d₂ : ℝ, ∀ s t : ℝ,
      evalTPB p₂ s t = evalTPB p₁ ((1 - s) * a₁ + s * b₁)
        ((1 - s) * (1 - t) * a₂ + (1 - s) * t * d₂ + s * t * c₂ + s * (1 - t) * b₂)) :
    HaveCoincidence p₁ p₂ := by
  rcases h with ⟨a₁, b₁, a₂, b₂, c₂, d₂, heq⟩
  refine haveCoincidence_of_eval_box_range (min a₁ b₁) (max a₁ b₁)
    (min a₂ (min b₂ (min c₂ d₂))) (max a₂ (max b₂ (max c₂ d₂))) fun s hs t ht ↦ ?_
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  refine ⟨_, ⟨by nlinarith [min_le_left a₁ b₁, min_le_right a₁ b₁, hs.1],
    by nlinarith [le_max_left a₁ b₁, le_max_right a₁ b₁, hs.1]⟩,
    _, bilinear_convex_comb_mem_Icc a₂ b₂ c₂ d₂ s t hs ht, (heq s t).symm⟩

end Remark2MixedNM

end Papers.arxiv_2310_18337
