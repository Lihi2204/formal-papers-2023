module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuaifeng Li, Yasuhiro Miyazawa, Koshiro Yamaguchi, Panayotis G. Kevrekidis, and Jinkyu Yang,
"Geometry-informed dynamic mode decomposition in origami dynamics", arXiv:2303.04323 (v1),
https://arxiv.org/abs/2303.04323v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_04323.TopologicalChain
public import Papers.arxiv_2303_04323.BlochEigenframes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Non-Abelian Wilson Loop and Discrete Quantized Zak Phase of the Kresling Origami Chain

This module formalizes the non-Abelian two-band discrete Wilson loop, periodic `U(2)` gauge
invariance, reality, convergence `det 𝒲_loop → -1`, and quantized Zak phase
`φ_{1,2} = φ_{3,4} = π` of the unmodified discrete Wilson loop on the exact orthonormal Bloch
eigenframes of `blochDynamicalMat`, together with the literal Eq. (11) erratum counterexamples
from Section III (Eq. (11), Fig. 2(b)) of Li, Miyazawa, Yamaguchi, Kevrekidis,
and Yang (`arXiv:2303.04323v1`). The continuum non-Abelian Berry connection and parallel-transport
Wilson-line ODE are formalized in `Papers.arxiv_2303_04323.ContinuumZakPhase`.

## Main declarations

* `Papers.arxiv_2303_04323.wilsonLinkMat`, `Papers.arxiv_2303_04323.wilsonLinkMatLiteral`,
  `Papers.arxiv_2303_04323.gaugeTransformFrame`, `Papers.arxiv_2303_04323.wilsonLoopProd`,
  `Papers.arxiv_2303_04323.zakPhaseTwoBand`, `Papers.arxiv_2303_04323.zakPhaseTwoBandSum`,
  `Papers.arxiv_2303_04323.zakPhaseTwoBandLiteral`: Wilson-loop link matrices, loop product, and
  two-band Zak phase formulations.
* `Papers.arxiv_2303_04323.wilsonLinkMat_gauge`, `Papers.arxiv_2303_04323.wilsonLoopProd_gauge`,
  `Papers.arxiv_2303_04323.wilsonLoopDet_gauge_inv`,
  `Papers.arxiv_2303_04323.zakPhaseTwoBand_gauge_inv`: periodic `U(2)` gauge covariance and
  invariance.
* `Papers.arxiv_2303_04323.kreslingLowerBlochFrameCont_orthonormal`,
  `Papers.arxiv_2303_04323.kreslingUpperBlochFrameCont_orthonormal`,
  `Papers.arxiv_2303_04323.kreslingLowerBlochFrame_orthonormal`,
  `Papers.arxiv_2303_04323.kreslingUpperBlochFrame_orthonormal`: frame orthonormality.
* `Papers.arxiv_2303_04323.wilsonLinkMat_kreslingUpper_eq_lower`,
  `Papers.arxiv_2303_04323.wilsonLoopProd_kreslingUpper_eq_lower`,
  `Papers.arxiv_2303_04323.wilsonLoopProd_kresling_det_im`,
  `Papers.arxiv_2303_04323.wilsonLinkMat_kresling_bzEdge`,
  `Papers.arxiv_2303_04323.tendsto_wilsonLoopProd_kresling_det`,
  `Papers.arxiv_2303_04323.zakPhaseTwoBand_kresling_eventually_eq_pi`,
  `Papers.arxiv_2303_04323.zakPhaseTwoBand_paperChain_eq_pi`,
  `Papers.arxiv_2303_04323.zakPhaseTwoBandSum_kreslingUpper_eq_lower`,
  `Papers.arxiv_2303_04323.zakPhaseTwoBandSum_kresling_eventually_eq_neg_pi`,
  `Papers.arxiv_2303_04323.zakPhaseTwoBandSum_paperChain_eq_neg_pi`: reality, `det → -1`
  convergence, and quantized Zak phases `+π` (principal `(-π, π]` loop-product branch) and `-π`
  (unreduced corrected Eq. (11) stepwise sum, `≡ +π (mod 2π)`, `exp(i φ) = -1`) under standard
  Lean axioms.
* `Papers.arxiv_2303_04323.zakPhaseTwoBandLiteral_not_gauge_inv`,
  `Papers.arxiv_2303_04323.zakPhaseTwoBandLiteral_drops_first_band`,
  `Papers.arxiv_2303_04323.zakPhaseTwoBandLiteral_eq_zero_first_band_wind`: explicit theorems
  and counterexamples disproving the literal Eq. (11) `(0, 0)`-norm formula.

## Formalization Notes

In `arXiv:2303.04323v1`, Section III, Eq. (11), the upper summation limit is printed as `k - 1`
instead of `N_k - 1` and the `2 × 2` determinant inside `\mathrm{Im} \ln` places the
same-momentum norm `\langle U^q_k | U^q_k \rangle` in the `(0, 0)` entry instead of the
adjacent-momentum overlap `\langle U^q_k | U^q_{k+1} \rangle` (while the `(1, 1)` entry already
prints `\langle U^{q+1}_k | U^{q+1}_{k+1} \rangle`). The literal Eq. (11) formula fails periodic
gauge invariance (`zakPhaseTwoBandLiteral_not_gauge_inv`), drops the first band completely on
frames with vanishing adjacent inter-band overlaps (`zakPhaseTwoBandLiteral_drops_first_band`), and
evaluates to `0` (`exp(i φ) = 1 ≠ -1`) even when band `0` winds by `π` while band `1` is constant
(`zakPhaseTwoBandLiteral_eq_zero_first_band_wind`), whereas the standard non-Abelian Wilson loop
yields `φ_{1,2} = φ_{3,4} = π`.
-/

public section

namespace Papers.arxiv_2303_04323

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

section WilsonLoop

/-- Adjacent-momentum Wilson-loop overlap matrix `𝒲_{a, b} = ⟪U_a, V_b⟫` between two `r`-band
Bloch frames `U, V : Fin r → (Fin N → ℂ)`. -/
def wilsonLinkMat {r N : ℕ} (U V : Fin r → Fin N → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun a b ↦ ∑ i : Fin N, star (U a i) * V b i

/-- Literal Eq. (11) `2 × 2` link matrix placing the same-momentum norm `⟪U₀, U₀⟫` in the
`(0, 0)` entry and adjacent-momentum overlaps `⟪Uₐ, V_b⟫` in the remaining entries
(`(0, 1)`, `(1, 0)`, and `(1, 1)`). -/
def wilsonLinkMatLiteral {N : ℕ} (U V : Fin 2 → Fin N → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦
    if a = 0 ∧ b = 0 then ∑ i : Fin N, star (U 0 i) * U 0 i
    else ∑ i : Fin N, star (U a i) * V b i

/-- Right-multiplication `U(r)` gauge transformation `(U · G)_a = ∑_b U_b G_{b, a}` acting on an
`r`-band Bloch frame `U`. -/
def gaugeTransformFrame {r N : ℕ} (U : Fin r → Fin N → ℂ) (G : Matrix (Fin r) (Fin r) ℂ) :
    Fin r → Fin N → ℂ :=
  fun a i ↦ ∑ b : Fin r, U b i * G b a

/-- Ordered Wilson-loop product `∏_{m = 0}^{N_k - 1} 𝒲(U_m, U_{(m + 1) mod N_k})` around a
discrete `N_k`-point Brillouin zone grid. -/
def wilsonLoopProd {r N N_k : ℕ} [NeZero N_k] (U : Fin N_k → Fin r → Fin N → ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  (List.ofFn fun m : Fin N_k ↦
    wilsonLinkMat (U m) (U ⟨(m.val + 1) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩)).foldl
    (· * ·) 1

/-- Principal-branch two-band Zak phase `φ_{q, q+1} = arg(conj(det 𝒲_loop))` in `(-π, π]`
(agreeing with `-arg(det 𝒲_loop)` away from the negative real axis and equal to `+π` when
`det 𝒲_loop < 0`). -/
noncomputable def zakPhaseTwoBand {N N_k : ℕ} [NeZero N_k]
    (U : Fin N_k → Fin 2 → Fin N → ℂ) : ℝ :=
  Complex.arg (star (wilsonLoopProd U).det)

/-- Stepwise logarithmic two-band Wilson-loop sum
`φ_{q, q+1} = -∑_{m = 0}^{N_k - 1} Im ln det 𝒲(U_m, U_{m+1})` (corrected Eq. (11)). -/
noncomputable def zakPhaseTwoBandSum {N N_k : ℕ} [NeZero N_k]
    (U : Fin N_k → Fin 2 → Fin N → ℂ) : ℝ :=
  -∑ m : Fin N_k,
    (Complex.log
      (wilsonLinkMat (U m) (U ⟨(m.val + 1) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩)).det).im

/-- Literal Eq. (11) two-band sum using `wilsonLinkMatLiteral` (with same-momentum `(0, 0)`
entry `⟪U^q_k, U^q_k⟫` and adjacent-momentum `(1, 1)` entry `⟪U^{q+1}_k, U^{q+1}_{k+1}⟫`). -/
noncomputable def zakPhaseTwoBandLiteral {N N_k : ℕ} [NeZero N_k]
    (U : Fin N_k → Fin 2 → Fin N → ℂ) : ℝ :=
  -∑ m : Fin N_k,
    (Complex.log
      (wilsonLinkMatLiteral (U m) (U ⟨(m.val + 1) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩)).det).im

/-- Covariance of a single Wilson-loop link matrix under local `U(r)` frame rotations:
`𝒲(U · G₁, V · G₂) = G₁ᴴ * 𝒲(U, V) * G₂`. -/
theorem wilsonLinkMat_gauge {r N : ℕ} (U V : Fin r → Fin N → ℂ)
    (G₁ G₂ : Matrix (Fin r) (Fin r) ℂ) :
    wilsonLinkMat (gaugeTransformFrame U G₁) (gaugeTransformFrame V G₂) =
      G₁ᴴ * wilsonLinkMat U V * G₂ := by
  ext a b
  simp only [wilsonLinkMat, gaugeTransformFrame, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul']
  calc
    ∑ i : Fin N, (∑ c : Fin r, star (U c i) * star (G₁ c a)) * (∑ d : Fin r, V d i * G₂ d b)
      = ∑ i : Fin N, ∑ c : Fin r, ∑ d : Fin r,
          (star (G₁ c a) * (star (U c i) * V d i)) * G₂ d b := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        ring
    _ = ∑ d : Fin r, ∑ c : Fin r, ∑ i : Fin N,
          (star (G₁ c a) * (star (U c i) * V d i)) * G₂ d b := by
        rw [Finset.sum_comm]
        have hswap : ∀ c : Fin r, ∑ i : Fin N, ∑ d : Fin r,
            (star (G₁ c a) * (star (U c i) * V d i)) * G₂ d b =
            ∑ d : Fin r, ∑ i : Fin N,
            (star (G₁ c a) * (star (U c i) * V d i)) * G₂ d b := fun _ ↦ Finset.sum_comm
        simp_rw [hswap]
        rw [Finset.sum_comm]
    _ = ∑ d : Fin r, (∑ c : Fin r, star (G₁ c a) * ∑ i : Fin N, star (U c i) * V d i) * G₂ d b := by
        simp only [Finset.sum_mul, Finset.mul_sum]

private lemma finRange_succ_append (k : ℕ) :
    List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_finRange, List.getElem_append, List.length_map,
      List.length_finRange] at h₁ h₂ ⊢
    split_ifs with hlt
    · simp
    · have hi : i = k := by omega
      subst hi
      simp [Fin.ext_iff]

private lemma foldl_wilsonLinkMat_gauge {r N N_k : ℕ} [NeZero N_k]
    (U : Fin N_k → Fin r → Fin N → ℂ) (G : Fin N_k → Matrix (Fin r) (Fin r) ℂ)
    (hG : ∀ m : Fin N_k, (G m)ᴴ * G m = 1) (m₀ : ℕ) :
    ∀ k : ℕ,
      ((List.finRange k).map fun j : Fin k ↦
        let m : Fin N_k := ⟨(m₀ + j.val) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩
        let m' : Fin N_k := ⟨(m.val + 1) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩
        wilsonLinkMat (gaugeTransformFrame (U m) (G m))
          (gaugeTransformFrame (U m') (G m'))).foldl (· * ·) 1 =
        (G ⟨m₀ % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩)ᴴ *
          (((List.finRange k).map fun j : Fin k ↦
            let m : Fin N_k := ⟨(m₀ + j.val) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩
            let m' : Fin N_k := ⟨(m.val + 1) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩
            wilsonLinkMat (U m) (U m')).foldl (· * ·) 1) *
          G ⟨(m₀ + k) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩
  | 0 => by
    simp only [List.finRange_zero, List.map_nil, List.foldl_nil, Nat.add_zero, Matrix.mul_one]
    exact (hG ⟨m₀ % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩).symm
  | k + 1 => by
    rw [finRange_succ_append, List.map_append, List.map_map, List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil,
      List.map_append, List.map_map, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    have hih : ((List.finRange k).map (
        (fun j : Fin (k + 1) ↦
          let m : Fin N_k := ⟨(m₀ + j.val) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩
          let m' : Fin N_k := ⟨(m.val + 1) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩
          wilsonLinkMat (gaugeTransformFrame (U m) (G m))
            (gaugeTransformFrame (U m') (G m'))) ∘ Fin.castSucc)).foldl (· * ·) 1 =
        (G ⟨m₀ % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩)ᴴ *
          (((List.finRange k).map (
            (fun j : Fin (k + 1) ↦
              let m : Fin N_k := ⟨(m₀ + j.val) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩
              let m' : Fin N_k := ⟨(m.val + 1) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩
              wilsonLinkMat (U m) (U m')) ∘ Fin.castSucc)).foldl (· * ·) 1) *
          G ⟨(m₀ + k) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩ :=
      foldl_wilsonLinkMat_gauge U G hG m₀ k
    rw [hih]
    simp only [Fin.val_last]
    have hidx : (⟨((m₀ + k) % N_k + 1) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩ : Fin N_k) =
        ⟨(m₀ + (k + 1)) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩ := by
      ext
      simp only [Nat.mod_add_mod, ← Nat.add_assoc]
    set mK : Fin N_k := ⟨(m₀ + k) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩
    set mK1 : Fin N_k := ⟨(m₀ + (k + 1)) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩
    have hstep : wilsonLinkMat (gaugeTransformFrame (U mK) (G mK))
        (gaugeTransformFrame (U mK1) (G mK1)) = (G mK)ᴴ * wilsonLinkMat (U mK) (U mK1) * G mK1 :=
      wilsonLinkMat_gauge (U mK) (U mK1) (G mK) (G mK1)
    have hidx' : (⟨(mK.val + 1) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩ : Fin N_k) = mK1 := hidx
    rw [hidx', hstep]
    set P0 := (G ⟨m₀ % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩)ᴴ
    set M := ((List.finRange k).map fun j : Fin k ↦
      let m : Fin N_k := ⟨(m₀ + j.val) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩
      let m' : Fin N_k := ⟨(m.val + 1) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩
      wilsonLinkMat (U m) (U m')).foldl (· * ·) 1
    calc
      (P0 * M * G mK) * ((G mK)ᴴ * wilsonLinkMat (U mK) (U mK1) * G mK1)
        = P0 * M * (G mK * (G mK)ᴴ) * wilsonLinkMat (U mK) (U mK1) * G mK1 := by
          simp only [Matrix.mul_assoc]
      _ = P0 * M * 1 * wilsonLinkMat (U mK) (U mK1) * G mK1 := by
          rw [mul_eq_one_comm.mp (hG mK)]
      _ = P0 * (M * wilsonLinkMat (U mK) (U mK1)) * G mK1 := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- **Periodic `U(r)` Gauge Covariance of the Wilson Loop**: under any periodic family of unitary
matrices `G : Fin N_k → Matrix (Fin r) (Fin r) ℂ` (`(G m)ᴴ * G m = 1`), the closed Wilson-loop
product transforms by unitary conjugation `𝒲_loop(U · G) = G₀ᴴ * 𝒲_loop(U) * G₀`. -/
theorem wilsonLoopProd_gauge {r N N_k : ℕ} [NeZero N_k] (U : Fin N_k → Fin r → Fin N → ℂ)
    (G : Fin N_k → Matrix (Fin r) (Fin r) ℂ) (hG : ∀ m : Fin N_k, (G m)ᴴ * G m = 1) :
    wilsonLoopProd (fun m ↦ gaugeTransformFrame (U m) (G m)) =
      (G ⟨0, NeZero.pos N_k⟩)ᴴ * wilsonLoopProd U * G ⟨0, NeZero.pos N_k⟩ := by
  have hofFn : ∀ V : Fin N_k → Fin r → Fin N → ℂ,
      wilsonLoopProd V =
        ((List.finRange N_k).map fun j : Fin N_k ↦
          let m : Fin N_k := ⟨(0 + j.val) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩
          let m' : Fin N_k := ⟨(m.val + 1) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩
          wilsonLinkMat (V m) (V m')).foldl (· * ·) 1 := by
    intro V
    simp only [wilsonLoopProd, List.ofFn_eq_map, Nat.zero_add]
    congr 2
    ext j
    have hj : (⟨j.val % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩ : Fin N_k) = j := by
      ext; exact Nat.mod_eq_of_lt j.isLt
    simp [hj]
  rw [hofFn, hofFn, foldl_wilsonLinkMat_gauge U G hG 0 N_k]
  have h0 : (⟨0 % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩ : Fin N_k) = ⟨0, NeZero.pos N_k⟩ := by
    ext; simp
  have hN : (⟨(0 + N_k) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩ : Fin N_k) =
      ⟨0, NeZero.pos N_k⟩ := by
    ext; simp
  rw [h0, hN]

/-- **Gauge Invariance of the Wilson-Loop Determinant and Two-Band Zak Phase**: for any periodic
unitary gauge transformation `G`, `det 𝒲_loop(U · G) = det 𝒲_loop(U)` and
`zakPhaseTwoBand (U · G) = zakPhaseTwoBand U`. -/
theorem wilsonLoopDet_gauge_inv {r N N_k : ℕ} [NeZero N_k] (U : Fin N_k → Fin r → Fin N → ℂ)
    (G : Fin N_k → Matrix (Fin r) (Fin r) ℂ) (hG : ∀ m : Fin N_k, (G m)ᴴ * G m = 1) :
    (wilsonLoopProd (fun m ↦ gaugeTransformFrame (U m) (G m))).det =
      (wilsonLoopProd U).det := by
  rw [wilsonLoopProd_gauge U G hG, Matrix.det_mul, Matrix.det_mul]
  set G₀ := G ⟨0, NeZero.pos N_k⟩
  have hdet : G₀ᴴ.det * G₀.det = 1 := by
    rw [← Matrix.det_mul, hG ⟨0, NeZero.pos N_k⟩, Matrix.det_one]
  calc
    G₀ᴴ.det * (wilsonLoopProd U).det * G₀.det
      = (G₀ᴴ.det * G₀.det) * (wilsonLoopProd U).det := by ring
    _ = (wilsonLoopProd U).det := by rw [hdet, one_mul]

/-- Gauge invariance of `zakPhaseTwoBand` under periodic `U(2)` gauge transformations. -/
theorem zakPhaseTwoBand_gauge_inv {N N_k : ℕ} [NeZero N_k] (U : Fin N_k → Fin 2 → Fin N → ℂ)
    (G : Fin N_k → Matrix (Fin 2) (Fin 2) ℂ) (hG : ∀ m : Fin N_k, (G m)ᴴ * G m = 1) :
    zakPhaseTwoBand (fun m ↦ gaugeTransformFrame (U m) (G m)) = zakPhaseTwoBand U := by
  simp only [zakPhaseTwoBand, wilsonLoopDet_gauge_inv U G hG]

end WilsonLoop

section FrameOrthonormality

private lemma kreslingLowerBlochFrame_eq_cont (c : AlternatingChainParams) (N_k : ℕ)
    (m : Fin N_k) :
    kreslingLowerBlochFrame c N_k m =
      kreslingLowerBlochFrameCont c (bzGridPoint c N_k m) := by
  rw [kreslingLowerBlochFrame_def, kreslingLowerBlochFrameCont_def]

private lemma kreslingUpperBlochFrame_eq_cont (c : AlternatingChainParams) (N_k : ℕ)
    (m : Fin N_k) :
    kreslingUpperBlochFrame c N_k m =
      kreslingUpperBlochFrameCont c (bzGridPoint c N_k m) := by
  rw [kreslingUpperBlochFrame_def, kreslingUpperBlochFrameCont_def]

/-- Orthonormality of the continuum lower-band Bloch frame `kreslingLowerBlochFrameCont c k`. -/
theorem kreslingLowerBlochFrameCont_orthonormal (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    wilsonLinkMat (kreslingLowerBlochFrameCont c k) (kreslingLowerBlochFrameCont c k) = 1 := by
  have horth := kreslingBlochVecs_orthonormal c hm hj hκ₁ hκ₂ hγ k hcos
  ext a b
  rw [wilsonLinkMat, Matrix.of_apply, kreslingLowerBlochFrameCont_def]
  fin_cases a <;> fin_cases b
  · simpa using horth 0 0
  · simpa using horth 0 1
  · simpa using horth 1 0
  · simpa using horth 1 1

/-- Orthonormality of the continuum upper-band Bloch frame `kreslingUpperBlochFrameCont c k`. -/
theorem kreslingUpperBlochFrameCont_orthonormal (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    wilsonLinkMat (kreslingUpperBlochFrameCont c k) (kreslingUpperBlochFrameCont c k) = 1 := by
  have horth := kreslingBlochVecs_orthonormal c hm hj hκ₁ hκ₂ hγ k hcos
  ext a b
  rw [wilsonLinkMat, Matrix.of_apply, kreslingUpperBlochFrameCont_def]
  fin_cases a <;> fin_cases b
  · simpa using horth 2 2
  · simpa using horth 2 3
  · simpa using horth 3 2
  · simpa using horth 3 3

/-- Orthonormality of `kreslingLowerBlochFrame c N_k m` at every Brillouin-zone grid point `m`. -/
theorem kreslingLowerBlochFrame_orthonormal (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hh : c.h₀ ≠ 0) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (N_k : ℕ) [NeZero N_k] (m : Fin N_k) :
    wilsonLinkMat (kreslingLowerBlochFrame c N_k m) (kreslingLowerBlochFrame c N_k m) = 1 := by
  rw [kreslingLowerBlochFrame_eq_cont]
  exact kreslingLowerBlochFrameCont_orthonormal c hm hj hκ₁ hκ₂ hγ (bzGridPoint c N_k m)
    (by linarith [bzGridPoint_cos_nonneg c hh N_k m])

/-- Orthonormality of `kreslingUpperBlochFrame c N_k m` at every Brillouin-zone grid point `m`. -/
theorem kreslingUpperBlochFrame_orthonormal (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hh : c.h₀ ≠ 0) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (N_k : ℕ) [NeZero N_k] (m : Fin N_k) :
    wilsonLinkMat (kreslingUpperBlochFrame c N_k m) (kreslingUpperBlochFrame c N_k m) = 1 := by
  rw [kreslingUpperBlochFrame_eq_cont]
  exact kreslingUpperBlochFrameCont_orthonormal c hm hj hκ₁ hκ₂ hγ (bzGridPoint c N_k m)
    (by linarith [bzGridPoint_cos_nonneg c hh N_k m])

end FrameOrthonormality

section DiscreteWilsonLoop

private noncomputable def blochFrameOf2D (c : AlternatingChainParams) (k : ℝ)
    (ue uo : ℝ × ℝ) : Fin 2 → Fin 4 → ℂ :=
  ![chiralBasisMat c k *ᵥ ![(ue.1 : ℂ), (ue.2 : ℂ), 0, 0],
    chiralBasisMat c k *ᵥ ![0, 0, (uo.1 : ℂ), (uo.2 : ℂ)]]

private lemma wilsonLinkMat_blochFrameOf2D_aux (e₁ e₂ s q : ℂ)
    (hs_conj : starRingEnd ℂ s = s) (hs2 : s ^ 2 = 1 / 2)
    (hq : starRingEnd ℂ e₁ * e₂ = q) (ue₁ uo₁ ue₂ uo₂ : ℝ × ℝ) :
    let V₁ : Matrix (Fin 4) (Fin 4) ℂ :=
      !![s, 0, s, 0; s * e₁, 0, -(s * e₁), 0; 0, -Complex.I * s, 0, Complex.I * s;
         0, Complex.I * s * e₁, 0, Complex.I * s * e₁]
    let V₂ : Matrix (Fin 4) (Fin 4) ℂ :=
      !![s, 0, s, 0; s * e₂, 0, -(s * e₂), 0; 0, -Complex.I * s, 0, Complex.I * s;
         0, Complex.I * s * e₂, 0, Complex.I * s * e₂]
    wilsonLinkMat
      ![V₁ *ᵥ ![(ue₁.1 : ℂ), (ue₁.2 : ℂ), 0, 0], V₁ *ᵥ ![0, 0, (uo₁.1 : ℂ), (uo₁.2 : ℂ)]]
      ![V₂ *ᵥ ![(ue₂.1 : ℂ), (ue₂.2 : ℂ), 0, 0], V₂ *ᵥ ![0, 0, (uo₂.1 : ℂ), (uo₂.2 : ℂ)]] =
      !![((1 + q) / 2) * ((ue₁.1 * ue₂.1 + ue₁.2 * ue₂.2 : ℝ) : ℂ),
         ((1 - q) / 2) * ((ue₁.1 * uo₂.1 - ue₁.2 * uo₂.2 : ℝ) : ℂ);
         ((1 - q) / 2) * ((uo₁.1 * ue₂.1 - uo₁.2 * ue₂.2 : ℝ) : ℂ),
         ((1 + q) / 2) * ((uo₁.1 * uo₂.1 + uo₁.2 * uo₂.2 : ℝ) : ℂ)] := by
  intro V₁ V₂
  have hq' : ∀ x : ℂ, x * starRingEnd ℂ e₁ * e₂ = x * q := fun x ↦ by rw [mul_assoc, hq]
  ext a b
  fin_cases a <;> fin_cases b
  all_goals
    simp only [wilsonLinkMat, V₁, V₂, Fin.sum_univ_four, Matrix.of_apply]
    simp [hs_conj, Complex.conj_ofReal]
  all_goals
    ring_nf
    simp only [hs2, Complex.I_sq, hq']
    ring1

private lemma wilsonLinkMat_blochFrameOf2D (c : AlternatingChainParams) (k₁ k₂ : ℝ)
    (ue₁ uo₁ ue₂ uo₂ : ℝ × ℝ) :
    let q : ℂ := Complex.exp (Complex.I * ((k₂ * c.h₀ - k₁ * c.h₀ : ℝ) : ℂ))
    wilsonLinkMat (blochFrameOf2D c k₁ ue₁ uo₁) (blochFrameOf2D c k₂ ue₂ uo₂) =
      !![((1 + q) / 2) * ((ue₁.1 * ue₂.1 + ue₁.2 * ue₂.2 : ℝ) : ℂ),
         ((1 - q) / 2) * ((ue₁.1 * uo₂.1 - ue₁.2 * uo₂.2 : ℝ) : ℂ);
         ((1 - q) / 2) * ((uo₁.1 * ue₂.1 - uo₁.2 * ue₂.2 : ℝ) : ℂ),
         ((1 + q) / 2) * ((uo₁.1 * uo₂.1 + uo₁.2 * uo₂.2 : ℝ) : ℂ)] := by
  intro q
  refine wilsonLinkMat_blochFrameOf2D_aux (Complex.exp (Complex.I * ((k₁ * c.h₀ : ℝ) : ℂ)))
    (Complex.exp (Complex.I * ((k₂ * c.h₀ : ℝ) : ℂ))) ((1 / Real.sqrt 2 : ℝ) : ℂ) q
    (Complex.conj_ofReal _) ?_ ?_ ue₁ uo₁ ue₂ uo₂
  · rw [sq, ← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]; norm_num
  · dsimp [q]; rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]; ring

private lemma kreslingLowerBlochFrameCont_eq_blochFrameOf2D (c : AlternatingChainParams)
    (k : ℝ) :
    kreslingLowerBlochFrameCont c k =
      blochFrameOf2D c k (evenLower2D c k) (oddLower2D c k) := by
  rw [kreslingLowerBlochFrameCont_def, kreslingEvenLowerVec_def, kreslingOddLowerVec_def]
  rfl

private lemma kreslingUpperBlochFrameCont_eq_blochFrameOf2D (c : AlternatingChainParams)
    (k : ℝ) :
    kreslingUpperBlochFrameCont c k =
      blochFrameOf2D c k (evenUpper2D c k) (oddUpper2D c k) := by
  rw [kreslingUpperBlochFrameCont_def, kreslingEvenUpperVec_def, kreslingOddUpperVec_def]
  rfl

/-- **Upper- and Lower-Band Link-Matrix Equality**: for any `k₁, k₂ : ℝ`, the two-band
Wilson-loop overlap matrix of the upper eigenframe coincides entrywise with that of the lower
eigenframe. -/
theorem wilsonLinkMat_kreslingUpper_eq_lower (c : AlternatingChainParams) (k₁ k₂ : ℝ) :
    wilsonLinkMat (kreslingUpperBlochFrameCont c k₁) (kreslingUpperBlochFrameCont c k₂) =
      wilsonLinkMat (kreslingLowerBlochFrameCont c k₁) (kreslingLowerBlochFrameCont c k₂) := by
  rw [kreslingUpperBlochFrameCont_eq_blochFrameOf2D, kreslingUpperBlochFrameCont_eq_blochFrameOf2D,
    kreslingLowerBlochFrameCont_eq_blochFrameOf2D, kreslingLowerBlochFrameCont_eq_blochFrameOf2D,
    wilsonLinkMat_blochFrameOf2D, wilsonLinkMat_blochFrameOf2D]
  have h1 : (evenUpper2D c k₁).1 * (evenUpper2D c k₂).1 +
      (evenUpper2D c k₁).2 * (evenUpper2D c k₂).2 =
      (evenLower2D c k₁).1 * (evenLower2D c k₂).1 +
      (evenLower2D c k₁).2 * (evenLower2D c k₂).2 := by
    rw [evenUpper2D_def, evenUpper2D_def, evenLower2D_def, evenLower2D_def]; dsimp only; ring
  have h2 : (evenUpper2D c k₁).1 * (oddUpper2D c k₂).1 -
      (evenUpper2D c k₁).2 * (oddUpper2D c k₂).2 =
      (evenLower2D c k₁).1 * (oddLower2D c k₂).1 -
      (evenLower2D c k₁).2 * (oddLower2D c k₂).2 := by
    rw [evenUpper2D_def, oddUpper2D_def, evenLower2D_def, oddLower2D_def]; dsimp only; ring
  have h3 : (oddUpper2D c k₁).1 * (evenUpper2D c k₂).1 -
      (oddUpper2D c k₁).2 * (evenUpper2D c k₂).2 =
      (oddLower2D c k₁).1 * (evenLower2D c k₂).1 -
      (oddLower2D c k₁).2 * (evenLower2D c k₂).2 := by
    rw [oddUpper2D_def, evenUpper2D_def, oddLower2D_def, evenLower2D_def]; dsimp only; ring
  have h4 : (oddUpper2D c k₁).1 * (oddUpper2D c k₂).1 +
      (oddUpper2D c k₁).2 * (oddUpper2D c k₂).2 =
      (oddLower2D c k₁).1 * (oddLower2D c k₂).1 +
      (oddLower2D c k₁).2 * (oddLower2D c k₂).2 := by
    rw [oddUpper2D_def, oddUpper2D_def, oddLower2D_def, oddLower2D_def]; dsimp only; ring
  rw [h1, h2, h3, h4]

/-- **Upper- and Lower-Band Discrete Wilson-Loop Equality**: every adjacent-momentum link matrix
and the full discrete Wilson-loop product of `kreslingUpperBlochFrame c N_k` coincide entrywise
with those of `kreslingLowerBlochFrame c N_k`. -/
theorem wilsonLoopProd_kreslingUpper_eq_lower (c : AlternatingChainParams)
    (N_k : ℕ) [NeZero N_k] :
    wilsonLoopProd (kreslingUpperBlochFrame c N_k) =
      wilsonLoopProd (kreslingLowerBlochFrame c N_k) := by
  simp only [wilsonLoopProd]
  congr 1
  refine List.ofFn_inj.mpr (funext fun m ↦ ?_)
  rw [kreslingUpperBlochFrame_eq_cont, kreslingUpperBlochFrame_eq_cont,
    kreslingLowerBlochFrame_eq_cont, kreslingLowerBlochFrame_eq_cont]
  exact wilsonLinkMat_kreslingUpper_eq_lower c _ _

private noncomputable def linkDetRealFactor (ue₁ uo₁ ue₂ uo₂ : ℝ × ℝ) (δ : ℝ) : ℝ :=
  Real.cos δ ^ 2 * (ue₁.1 * ue₂.1 + ue₁.2 * ue₂.2) * (uo₁.1 * uo₂.1 + uo₁.2 * uo₂.2) +
    Real.sin δ ^ 2 * (ue₁.1 * uo₂.1 - ue₁.2 * uo₂.2) * (uo₁.1 * ue₂.1 - uo₁.2 * ue₂.2)

private lemma wilsonLinkMat_blochFrameOf2D_det (c : AlternatingChainParams) (k₁ k₂ : ℝ)
    (ue₁ uo₁ ue₂ uo₂ : ℝ × ℝ) :
    let δ : ℝ := (k₂ * c.h₀ - k₁ * c.h₀) / 2
    (wilsonLinkMat (blochFrameOf2D c k₁ ue₁ uo₁) (blochFrameOf2D c k₂ ue₂ uo₂)).det =
      Complex.exp (Complex.I * ((k₂ * c.h₀ - k₁ * c.h₀ : ℝ) : ℂ)) *
        ((linkDetRealFactor ue₁ uo₁ ue₂ uo₂ δ : ℝ) : ℂ) := by
  intro δ
  rw [wilsonLinkMat_blochFrameOf2D, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  set E : ℂ := Complex.exp (Complex.I * (δ : ℂ))
  set Ebar : ℂ := Complex.exp (-Complex.I * (δ : ℂ))
  have hE2 : E ^ 2 =
      Complex.exp (Complex.I * ((k₂ : ℂ) * (c.h₀ : ℂ) - (k₁ : ℂ) * (c.h₀ : ℂ))) := by
    dsimp [E, δ]; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hEEbar : E * Ebar = 1 := by
    dsimp [E, Ebar]; rw [← Complex.exp_add]; simp
  have h1 : E = (Real.cos δ : ℂ) + (Real.sin δ : ℂ) * Complex.I := by
    dsimp [E]; rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Ebar = (Real.cos δ : ℂ) - (Real.sin δ : ℂ) * Complex.I := by
    dsimp [Ebar]
    rw [show -Complex.I * (δ : ℂ) = ((-δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hplus : ((1 + E ^ 2) / 2) ^ 2 = E ^ 2 * (Real.cos δ : ℂ) ^ 2 := by
    rw [show (Real.cos δ : ℂ) = (E + Ebar) / 2 by rw [h1, h2]; ring]
    calc ((1 + E ^ 2) / 2) ^ 2 = ((E * Ebar + E ^ 2) / 2) ^ 2 := by rw [hEEbar]
      _ = E ^ 2 * ((E + Ebar) / 2) ^ 2 := by ring
  have hminus : ((1 - E ^ 2) / 2) ^ 2 = -(E ^ 2 * (Real.sin δ : ℂ) ^ 2) := by
    rw [show (Real.sin δ : ℂ) = (Ebar - E) * Complex.I / 2 by
      rw [h1, h2]; ring_nf; rw [Complex.I_sq]; ring]
    calc ((1 - E ^ 2) / 2) ^ 2 = ((E * Ebar - E ^ 2) / 2) ^ 2 := by rw [hEEbar]
      _ = -(E ^ 2 * ((Ebar - E) * Complex.I / 2) ^ 2) := by
          ring_nf; rw [Complex.I_sq]; ring
  dsimp [linkDetRealFactor]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [← hE2]
  calc (((1 + E ^ 2) / 2) * ((ue₁.1 : ℂ) * (ue₂.1 : ℂ) + (ue₁.2 : ℂ) * (ue₂.2 : ℂ))) *
        (((1 + E ^ 2) / 2) * ((uo₁.1 : ℂ) * (uo₂.1 : ℂ) + (uo₁.2 : ℂ) * (uo₂.2 : ℂ))) -
      (((1 - E ^ 2) / 2) * ((ue₁.1 : ℂ) * (uo₂.1 : ℂ) - (ue₁.2 : ℂ) * (uo₂.2 : ℂ))) *
        (((1 - E ^ 2) / 2) * ((uo₁.1 : ℂ) * (ue₂.1 : ℂ) - (uo₁.2 : ℂ) * (ue₂.2 : ℂ)))
      = ((1 + E ^ 2) / 2) ^ 2 *
          ((ue₁.1 : ℂ) * (ue₂.1 : ℂ) + (ue₁.2 : ℂ) * (ue₂.2 : ℂ)) *
          ((uo₁.1 : ℂ) * (uo₂.1 : ℂ) + (uo₁.2 : ℂ) * (uo₂.2 : ℂ)) -
        ((1 - E ^ 2) / 2) ^ 2 *
          ((ue₁.1 : ℂ) * (uo₂.1 : ℂ) - (ue₁.2 : ℂ) * (uo₂.2 : ℂ)) *
          ((uo₁.1 : ℂ) * (ue₂.1 : ℂ) - (uo₁.2 : ℂ) * (ue₂.2 : ℂ)) := by ring
    _ = E ^ 2 * ((Real.cos δ : ℂ) ^ 2 *
          ((ue₁.1 : ℂ) * (ue₂.1 : ℂ) + (ue₁.2 : ℂ) * (ue₂.2 : ℂ)) *
          ((uo₁.1 : ℂ) * (uo₂.1 : ℂ) + (uo₁.2 : ℂ) * (uo₂.2 : ℂ)) +
        (Real.sin δ : ℂ) ^ 2 *
          ((ue₁.1 : ℂ) * (uo₂.1 : ℂ) - (ue₁.2 : ℂ) * (uo₂.2 : ℂ)) *
          ((uo₁.1 : ℂ) * (ue₂.1 : ℂ) - (uo₁.2 : ℂ) * (ue₂.2 : ℂ))) := by
        rw [hplus, hminus]; ring

private lemma foldl_mat2_det (l : List (Matrix (Fin 2) (Fin 2) ℂ))
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (l.foldl (· * ·) A).det = A.det * (l.map Matrix.det).prod := by
  induction l generalizing A with
  | nil => simp
  | cons M ms ih => rw [List.foldl_cons, ih, Matrix.det_mul, List.map_cons, List.prod_cons,
    mul_assoc]

private lemma fin_succ_mod_eq_add_one {N_k : ℕ} [NeZero N_k] (m : Fin N_k) :
    (⟨(m.val + 1) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩ : Fin N_k) = m + 1 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N_k)
  subst hn
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m' => rfl

private lemma kreslingLowerLink_det (c : AlternatingChainParams) (N_k : ℕ) [NeZero N_k]
    (m : Fin N_k) :
    (wilsonLinkMat (kreslingLowerBlochFrame c N_k m)
      (kreslingLowerBlochFrame c N_k
        ⟨(m.val + 1) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩)).det =
      Complex.exp (Complex.I *
        ((bzGridPoint c N_k (m + 1) * c.h₀ - bzGridPoint c N_k m * c.h₀ : ℝ) : ℂ)) *
        ((linkDetRealFactor (evenLower2D c (bzGridPoint c N_k m))
          (oddLower2D c (bzGridPoint c N_k m))
          (evenLower2D c (bzGridPoint c N_k (m + 1)))
          (oddLower2D c (bzGridPoint c N_k (m + 1)))
          ((bzGridPoint c N_k (m + 1) * c.h₀ - bzGridPoint c N_k m * c.h₀) / 2) : ℝ) : ℂ) := by
  rw [fin_succ_mod_eq_add_one m, kreslingLowerBlochFrame_eq_cont, kreslingLowerBlochFrame_eq_cont,
    kreslingLowerBlochFrameCont_eq_blochFrameOf2D,
    kreslingLowerBlochFrameCont_eq_blochFrameOf2D]
  exact wilsonLinkMat_blochFrameOf2D_det c (bzGridPoint c N_k m) (bzGridPoint c N_k (m + 1))
    (evenLower2D c (bzGridPoint c N_k m)) (oddLower2D c (bzGridPoint c N_k m))
    (evenLower2D c (bzGridPoint c N_k (m + 1))) (oddLower2D c (bzGridPoint c N_k (m + 1)))

private lemma wilsonLoopProd_kreslingLower_det (c : AlternatingChainParams)
    (N_k : ℕ) [NeZero N_k] :
    (wilsonLoopProd (kreslingLowerBlochFrame c N_k)).det =
      ((∏ m : Fin N_k,
        let m' : Fin N_k := m + 1
        let k₁ := bzGridPoint c N_k m
        let k₂ := bzGridPoint c N_k m'
        linkDetRealFactor (evenLower2D c k₁) (oddLower2D c k₁)
          (evenLower2D c k₂) (oddLower2D c k₂) ((k₂ * c.h₀ - k₁ * c.h₀) / 2) : ℝ) : ℂ) := by
  rw [wilsonLoopProd, foldl_mat2_det, Matrix.det_one, one_mul, List.map_ofFn, List.prod_ofFn]
  dsimp only [Function.comp_apply]
  rw [Finset.prod_congr rfl fun m _ ↦ kreslingLowerLink_det c N_k m, Finset.prod_mul_distrib]
  have hphase : (∏ m : Fin N_k, Complex.exp (Complex.I *
      ((bzGridPoint c N_k (m + 1) * c.h₀ - bzGridPoint c N_k m * c.h₀ : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_sum]
    have hreal : (∑ m : Fin N_k,
        (bzGridPoint c N_k (m + 1) * c.h₀ - bzGridPoint c N_k m * c.h₀)) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addRight (1 : Fin N_k))
        (fun m : Fin N_k ↦ bzGridPoint c N_k m * c.h₀)
    have hsum : (∑ m : Fin N_k, Complex.I *
        ((bzGridPoint c N_k (m + 1) * c.h₀ - bzGridPoint c N_k m * c.h₀ : ℝ) : ℂ)) = 0 := by
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, hreal]; simp
    rw [hsum, Complex.exp_zero]
  rw [hphase, one_mul]; push_cast; rfl

/-- **Reality of the Unmodified Discrete Wilson-Loop Determinant**: for EVERY `N_k ≥ 1`
(`[NeZero N_k]`) and any parameters `c`, the unmodified Wilson-loop determinants of both the
lower and upper Bloch eigenframes are purely real (`det.im = 0`). -/
theorem wilsonLoopProd_kresling_det_im (c : AlternatingChainParams) (N_k : ℕ) [NeZero N_k] :
    (wilsonLoopProd (kreslingLowerBlochFrame c N_k)).det.im = 0 ∧
      (wilsonLoopProd (kreslingUpperBlochFrame c N_k)).det.im = 0 := by
  have hlo : (wilsonLoopProd (kreslingLowerBlochFrame c N_k)).det.im = 0 := by
    rw [wilsonLoopProd_kreslingLower_det, Complex.ofReal_im]
  refine ⟨hlo, ?_⟩
  rw [wilsonLoopProd_kreslingUpper_eq_lower]
  exact hlo

/-- **Brillouin-Zone Boundary Overlap Matrix**: across the zone boundary `k = ±π / (2 h₀)`,
the exact Bloch eigenframes satisfy `𝒲(U(π / (2 h₀)), U(-π / (2 h₀))) = !![0, s; -s, 0]`
where `s = sign(c.γ) ∈ {+1, -1}`, which has determinant `+1`. -/
theorem wilsonLinkMat_kresling_bzEdge (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hh : c.h₀ ≠ 0) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0) :
    let s : ℂ := ((if 0 < c.γ then (1 : ℝ) else -1 : ℝ) : ℂ)
    wilsonLinkMat (kreslingLowerBlochFrameCont c (Real.pi / (2 * c.h₀)))
        (kreslingLowerBlochFrameCont c (-(Real.pi / (2 * c.h₀)))) =
      !![0, s; -s, 0] := by
  intro s
  set kMax := Real.pi / (2 * c.h₀)
  set kMin := -(Real.pi / (2 * c.h₀))
  have hk1 : kMax * c.h₀ = Real.pi / 2 := by dsimp [kMax]; field_simp [hh]
  have hk2 : kMin * c.h₀ = -(Real.pi / 2) := by dsimp [kMin]; field_simp [hh]
  have hq : Complex.exp (Complex.I * ((kMin * c.h₀ - kMax * c.h₀ : ℝ) : ℂ)) = -1 := by
    rw [hk1, hk2]
    have hpi : Complex.I * ((-(Real.pi / 2) - Real.pi / 2 : ℝ) : ℂ) =
        ((-Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hpi, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]
    simp
  rw [kreslingLowerBlochFrameCont_eq_blochFrameOf2D, kreslingLowerBlochFrameCont_eq_blochFrameOf2D,
    wilsonLinkMat_blochFrameOf2D, hq]
  have hplus0 : (1 + (-1 : ℂ)) / 2 = 0 := by norm_num
  have hminus1 : (1 - (-1 : ℂ)) / 2 = 1 := by norm_num
  rw [hplus0, hminus1, zero_mul, zero_mul, one_mul, one_mul]
  set u := 2 * c.κ₁ / c.m
  set v := 2 * c.κ₂ / c.j
  set g₀ := 2 * c.γ / Real.sqrt (c.m * c.j)
  have hmj : 0 < Real.sqrt (c.m * c.j) := Real.sqrt_pos.mpr (mul_pos hm hj)
  have hg₀_ne : g₀ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hγ) hmj.ne'
  set D := Real.sqrt ((u - v) ^ 2 + 4 * g₀ ^ 2)
  have hD_pos : 0 < D := by
    refine Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) ?_)
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero hg₀_ne)
  have hD2 : D ^ 2 = (u - v) ^ 2 + 4 * g₀ ^ 2 := Real.sq_sqrt (by positivity)
  set pe₀ := v - u + D
  set po₀ := u - v + D
  have hpe_pos : 0 < pe₀ := by
    have h := evenBlock_denom_pos c hm hj hκ₂ hγ kMax (by rw [hk1, Real.cos_pi_div_two]; norm_num)
    simpa [hk1, u, v, g₀, D, pe₀] using h
  have hpo_pos : 0 < po₀ := by
    have h := oddBlock_denom_pos c hm hj hκ₁ hγ kMax (by rw [hk1, Real.cos_pi_div_two]; norm_num)
    simpa [hk1, u, v, g₀, D, po₀] using h
  set ne₀ := Real.sqrt (pe₀ ^ 2 + 4 * g₀ ^ 2)
  set no₀ := Real.sqrt (po₀ ^ 2 + 4 * g₀ ^ 2)
  have hne_pos : 0 < ne₀ := Real.sqrt_pos.mpr (by positivity)
  have hno_pos : 0 < no₀ := Real.sqrt_pos.mpr (by positivity)
  have hpepo : pe₀ * po₀ = 4 * g₀ ^ 2 := by
    calc pe₀ * po₀ = D ^ 2 - (u - v) ^ 2 := by dsimp [pe₀, po₀]; ring
      _ = 4 * g₀ ^ 2 := by rw [hD2]; ring
  have hne2 : ne₀ ^ 2 = 2 * D * pe₀ := by
    rw [Real.sq_sqrt (by positivity), ← hpepo]; dsimp [pe₀, po₀]; ring
  have hno2 : no₀ ^ 2 = 2 * D * po₀ := by
    rw [Real.sq_sqrt (by positivity), ← hpepo]; dsimp [pe₀, po₀]; ring
  have hneno_sq : (ne₀ * no₀) ^ 2 = (4 * D * |g₀|) ^ 2 := by
    calc (ne₀ * no₀) ^ 2 = ne₀ ^ 2 * no₀ ^ 2 := by ring
      _ = (2 * D * pe₀) * (2 * D * po₀) := by rw [hne2, hno2]
      _ = 4 * D ^ 2 * (pe₀ * po₀) := by ring
      _ = 4 * D ^ 2 * (4 * g₀ ^ 2) := by rw [hpepo]
      _ = 4 * D ^ 2 * (4 * |g₀| ^ 2) := by rw [sq_abs]
      _ = (4 * D * |g₀|) ^ 2 := by ring
  have hneno : ne₀ * no₀ = 4 * D * |g₀| := by
    have h1 : 0 ≤ ne₀ * no₀ := (mul_pos hne_pos hno_pos).le
    have h2 : 0 ≤ 4 * D * |g₀| := by positivity
    nlinarith
  have hel1 : evenLower2D c kMax = (pe₀ / ne₀, -2 * g₀ / ne₀) := by
    rw [evenLower2D_def]; dsimp only; rw [hk1, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [u, v, g₀, D, pe₀, ne₀]
  have hol1 : oddLower2D c kMax = (-2 * g₀ / no₀, po₀ / no₀) := by
    rw [oddLower2D_def]; dsimp only; rw [hk1, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [u, v, g₀, D, po₀, no₀]
  have hel2 : evenLower2D c kMin = (pe₀ / ne₀, 2 * g₀ / ne₀) := by
    rw [evenLower2D_def]; dsimp only; rw [hk2, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
      Real.sin_pi_div_two]
    simp only [sub_zero, mul_one, add_zero, mul_neg, neg_mul, neg_neg, neg_sq]
    rfl
  have hol2 : oddLower2D c kMin = (2 * g₀ / no₀, po₀ / no₀) := by
    rw [oddLower2D_def]; dsimp only; rw [hk2, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
      Real.sin_pi_div_two]
    simp only [add_zero, mul_one, sub_zero, mul_neg, neg_mul, neg_neg, neg_sq]
    rfl
  have hsgn : g₀ / |g₀| = if 0 < c.γ then (1 : ℝ) else -1 := by
    by_cases hpos : 0 < c.γ
    · have hgpos : 0 < g₀ := by dsimp [g₀]; positivity
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), abs_of_pos hgpos, div_self hgpos.ne']
    · have hcneg : c.γ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hγ
      have hgneg : g₀ < 0 := by
        dsimp [g₀]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hcneg) hmj
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos), abs_of_neg hgneg, div_neg,
        div_self hgneg.ne]
  have h01 : (evenLower2D c kMax).1 * (oddLower2D c kMin).1 -
      (evenLower2D c kMax).2 * (oddLower2D c kMin).2 =
      if 0 < c.γ then (1 : ℝ) else -1 := by
    rw [hel1, hol2]
    calc (pe₀ / ne₀) * (2 * g₀ / no₀) - (-2 * g₀ / ne₀) * (po₀ / no₀)
        = 2 * g₀ * (pe₀ + po₀) / (ne₀ * no₀) := by ring
      _ = 2 * g₀ * (2 * D) / (4 * D * |g₀|) := by
          rw [hneno, show pe₀ + po₀ = 2 * D by dsimp [pe₀, po₀]; ring]
      _ = g₀ / |g₀| := by
          have h4D : 4 * D ≠ 0 := by positivity
          field_simp [h4D, abs_ne_zero.mpr hg₀_ne]
          norm_num
      _ = if 0 < c.γ then (1 : ℝ) else -1 := hsgn
  have h10 : (oddLower2D c kMax).1 * (evenLower2D c kMin).1 -
      (oddLower2D c kMax).2 * (evenLower2D c kMin).2 =
      -(if 0 < c.γ then (1 : ℝ) else -1) := by
    rw [hol1, hel2, ← h01, hel1, hol2]
    ring
  ext a b
  fin_cases a <;> fin_cases b <;> simp [s, h01, h10]

private lemma lipschitz_on_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hc : ContinuousOn f' (Set.Icc a b)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ L * |x - y| := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hlt_bound : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u < v →
      |f v - f u| ≤ max C 0 * (v - u) := by
    intro u v hu hv huv
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    have hcont : ContinuousOn f (Set.Icc u v) := fun t ht ↦
      (hd t (hsub ht)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' huv hcont
      (fun t ht ↦ hd t (hsub ⟨ht.1.le, ht.2.le⟩))
    have hbound : |f' ξ| ≤ max C 0 := le_trans
      (by simpa [Real.norm_eq_abs] using hC ξ (hsub ⟨hξ.1.le, hξ.2.le⟩)) (le_max_left _ _)
    have hdiff : f v - f u = f' ξ * (v - u) := by
      rw [hslope, div_mul_cancel₀ _ (by linarith)]
    rw [hdiff, abs_mul, abs_of_pos (by linarith : 0 < v - u)]
    exact mul_le_mul_of_nonneg_right hbound (by linarith)
  refine ⟨max C 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_pos (by linarith : 0 < y - x)]
    exact hlt_bound x y hx hy hxy
  · simp
  · rw [abs_of_pos (by linarith : 0 < x - y)]
    exact hlt_bound y x hy hx hyx

private lemma bzGridPoint_mem_Icc_abs (c : AlternatingChainParams) (hh : c.h₀ ≠ 0)
    (N_k : ℕ) [NeZero N_k] (m : Fin N_k) :
    bzGridPoint c N_k m ∈ Set.Icc (-(Real.pi / (2 * |c.h₀|))) (Real.pi / (2 * |c.h₀|)) := by
  have habs_pos : 0 < |c.h₀| := abs_pos.mpr hh
  have hN_pos : (0 : ℝ) < (N_k : ℝ) := Nat.cast_pos.mpr (NeZero.pos N_k)
  have hmul := bzGridPoint_mul_h₀ c hh N_k m
  have hdiv_nn : 0 ≤ (m.val : ℝ) * Real.pi / (N_k : ℝ) := by positivity
  have hdiv_le : (m.val : ℝ) * Real.pi / (N_k : ℝ) ≤ Real.pi :=
    (div_le_iff₀ hN_pos).mpr <| by
      nlinarith [Real.pi_pos, (Nat.cast_lt.mpr m.isLt : (m.val : ℝ) < N_k)]
  have hθ_abs : |bzGridPoint c N_k m * c.h₀| ≤ Real.pi / 2 := by
    rw [hmul, abs_le]; constructor <;> linarith
  rw [abs_mul] at hθ_abs
  exact abs_le.mp <| (le_div_iff₀ (by positivity)).mpr <| by linarith

private lemma bz_Icc_cos_gt_neg_one (c : AlternatingChainParams) (hh : c.h₀ ≠ 0)
    (k : ℝ) (hk : k ∈ Set.Icc (-(Real.pi / (2 * |c.h₀|))) (Real.pi / (2 * |c.h₀|))) :
    -1 < Real.cos (k * c.h₀) := by
  have habs_pos : 0 < |c.h₀| := abs_pos.mpr hh
  have hθ_abs : |k * c.h₀| ≤ Real.pi / 2 := by
    rw [abs_mul]
    calc |k| * |c.h₀| ≤ Real.pi / (2 * |c.h₀|) * |c.h₀| :=
          mul_le_mul_of_nonneg_right (abs_le.mpr hk) habs_pos.le
      _ = Real.pi / 2 := by field_simp [habs_pos.ne']
  linarith [Real.cos_nonneg_of_mem_Icc (abs_le.mp hθ_abs)]

private lemma bzGridPoint_succ_sub (c : AlternatingChainParams) (hh : c.h₀ ≠ 0)
    (N_k : ℕ) (j : Fin N_k) :
    bzGridPoint c (N_k + 1) (Fin.castSucc j + 1) -
        bzGridPoint c (N_k + 1) (Fin.castSucc j) =
      Real.pi / (((N_k + 1 : ℕ) : ℝ) * c.h₀) := by
  have hval : (Fin.castSucc j + 1 : Fin (N_k + 1)).val = j.val + 1 := by
    change (j.val + 1 % (N_k + 1)) % (N_k + 1) = j.val + 1
    rcases N_k with _ | n
    · exact absurd j.isLt (Nat.not_lt_zero _)
    · rw [Nat.mod_eq_of_lt (by omega : 1 < n + 1 + 1),
        Nat.mod_eq_of_lt (Nat.add_lt_add_right j.isLt 1)]
  have h1 := bzGridPoint_mul_h₀ c hh (N_k + 1) (Fin.castSucc j + 1)
  have h2 := bzGridPoint_mul_h₀ c hh (N_k + 1) (Fin.castSucc j)
  rw [hval] at h1; rw [Fin.val_castSucc] at h2
  have hsub : (bzGridPoint c (N_k + 1) (Fin.castSucc j + 1) -
      bzGridPoint c (N_k + 1) (Fin.castSucc j)) * c.h₀ = Real.pi / ((N_k + 1 : ℕ) : ℝ) := by
    rw [sub_mul, h1, h2]; push_cast; ring
  have hN1 : ((N_k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc bzGridPoint c (N_k + 1) (Fin.castSucc j + 1) - bzGridPoint c (N_k + 1) (Fin.castSucc j)
      = ((bzGridPoint c (N_k + 1) (Fin.castSucc j + 1) -
          bzGridPoint c (N_k + 1) (Fin.castSucc j)) * c.h₀) / c.h₀ := by field_simp [hh]
    _ = Real.pi / (((N_k + 1 : ℕ) : ℝ) * c.h₀) := by rw [hsub, div_div]

private lemma unit_dot_bounds {u₁ u₂ : ℝ × ℝ} {L d : ℝ}
    (hu₁ : u₁.1 ^ 2 + u₁.2 ^ 2 = 1) (hu₂ : u₂.1 ^ 2 + u₂.2 ^ 2 = 1)
    (h1 : |u₁.1 - u₂.1| ≤ L * d) (h2 : |u₁.2 - u₂.2| ≤ L * d) :
    1 - L ^ 2 * d ^ 2 ≤ u₁.1 * u₂.1 + u₁.2 * u₂.2 ∧
      u₁.1 * u₂.1 + u₁.2 * u₂.2 ≤ 1 ∧ -1 ≤ u₁.1 * u₂.1 + u₁.2 * u₂.2 := by
  have hs1 : (u₁.1 - u₂.1) ^ 2 ≤ (L * d) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hs2 : (u₁.2 - u₂.2) ^ 2 ≤ (L * d) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  refine ⟨by nlinarith, by nlinarith [sq_nonneg (u₁.1 - u₂.1), sq_nonneg (u₁.2 - u₂.2)],
    by nlinarith [sq_nonneg (u₁.1 + u₂.1), sq_nonneg (u₁.2 + u₂.2)]⟩

private lemma unit_cross_abs_le_one {u v : ℝ × ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (hv : v.1 ^ 2 + v.2 ^ 2 = 1) :
    |u.1 * v.1 - u.2 * v.2| ≤ 1 := by
  have hid : (u.1 * v.1 - u.2 * v.2) ^ 2 + (u.1 * v.2 + u.2 * v.1) ^ 2 =
      (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by ring
  rw [hu, hv, one_mul] at hid
  have hsq : (u.1 * v.1 - u.2 * v.2) ^ 2 ≤ 1 := by linarith [sq_nonneg (u.1 * v.2 + u.2 * v.1)]
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (u.1 * v.1 - u.2 * v.2)]

private lemma linkDetRealFactor_interior_bounds {ue₁ uo₁ ue₂ uo₂ : ℝ × ℝ} {δ L d : ℝ}
    (hue₁ : ue₁.1 ^ 2 + ue₁.2 ^ 2 = 1) (hue₂ : ue₂.1 ^ 2 + ue₂.2 ^ 2 = 1)
    (huo₁ : uo₁.1 ^ 2 + uo₁.2 ^ 2 = 1) (huo₂ : uo₂.1 ^ 2 + uo₂.2 ^ 2 = 1)
    (he1 : |ue₁.1 - ue₂.1| ≤ L * d) (he2 : |ue₁.2 - ue₂.2| ≤ L * d)
    (ho1 : |uo₁.1 - uo₂.1| ≤ L * d) (ho2 : |uo₁.2 - uo₂.2| ≤ L * d) :
    let K := 2 * L ^ 2 * d ^ 2 + 2 * δ ^ 2
    1 - K ≤ linkDetRealFactor ue₁ uo₁ ue₂ uo₂ δ ∧
      linkDetRealFactor ue₁ uo₁ ue₂ uo₂ δ ≤ 1 + K := by
  intro K
  set ae := ue₁.1 * ue₂.1 + ue₁.2 * ue₂.2
  set ao := uo₁.1 * uo₂.1 + uo₁.2 * uo₂.2
  set b₁ := ue₁.1 * uo₂.1 - ue₁.2 * uo₂.2
  set b₂ := uo₁.1 * ue₂.1 - uo₁.2 * ue₂.2
  obtain ⟨hae_lo, hae_hi, hae_neg1⟩ := unit_dot_bounds hue₁ hue₂ he1 he2
  obtain ⟨hao_lo, hao_hi, hao_neg1⟩ := unit_dot_bounds huo₁ huo₂ ho1 ho2
  have hprod_hi : ae * ao ≤ 1 := (abs_le.mp <| by
    rw [abs_mul]
    have h1 : |ae| ≤ 1 := abs_le.mpr ⟨hae_neg1, hae_hi⟩
    have h2 : |ao| ≤ 1 := abs_le.mpr ⟨hao_neg1, hao_hi⟩
    nlinarith [abs_nonneg ae, abs_nonneg ao]).2
  have hprod_lo : 1 - 2 * L ^ 2 * d ^ 2 ≤ ae * ao := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - ae) (by linarith : 0 ≤ 1 - ao)]
  have hb_abs : |b₁ * b₂| ≤ 1 := by
    rw [abs_mul]
    nlinarith [unit_cross_abs_le_one hue₁ huo₂, unit_cross_abs_le_one huo₁ hue₂,
      abs_nonneg b₁, abs_nonneg b₂]
  have hsin_sq : Real.sin δ ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs (Real.sin δ), ← sq_abs δ]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have hcos_sq : Real.cos δ ^ 2 = 1 - Real.sin δ ^ 2 := by linarith [Real.cos_sq_add_sin_sq δ]
  have hld : linkDetRealFactor ue₁ uo₁ ue₂ uo₂ δ =
      Real.cos δ ^ 2 * (ae * ao) + Real.sin δ ^ 2 * (b₁ * b₂) := by
    dsimp [linkDetRealFactor, ae, ao, b₁, b₂]; ring
  rw [hld]
  have hsin_nn : 0 ≤ Real.sin δ ^ 2 := sq_nonneg _
  have hcos_nn : 0 ≤ Real.cos δ ^ 2 := sq_nonneg _
  have hcos_le : Real.cos δ ^ 2 ≤ 1 := by linarith
  have hb_lo : -1 ≤ b₁ * b₂ := (abs_le.mp hb_abs).1
  have hb_hi : b₁ * b₂ ≤ 1 := (abs_le.mp hb_abs).2
  constructor
  · have ht1 : (1 - Real.sin δ ^ 2) * (1 - 2 * L ^ 2 * d ^ 2) ≤ Real.cos δ ^ 2 * (ae * ao) := by
      rw [hcos_sq]; exact mul_le_mul_of_nonneg_left hprod_lo (by linarith)
    dsimp [K]
    nlinarith [show 0 ≤ Real.sin δ ^ 2 * (2 * L ^ 2 * d ^ 2) by positivity]
  · have hnn : 0 ≤ 2 * L ^ 2 * d ^ 2 := by positivity
    dsimp [K]; nlinarith

private lemma tendsto_pow_bounds_one (C : ℝ) (hC : 0 ≤ C) :
    Filter.Tendsto (fun n : ℕ ↦ (1 - C / ((n + 1 : ℕ) : ℝ) ^ 2) ^ n) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun n : ℕ ↦ (1 + C / ((n + 1 : ℕ) : ℝ) ^ 2) ^ n) Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ C / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.div_atTop h1
  have hlo_lim : Filter.Tendsto (fun n : ℕ ↦ 1 - C / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have hhi_lim : Filter.Tendsto (fun n : ℕ ↦ Real.exp (C / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hinv
  have hdiv_le1 : ∀ n : ℕ, Nat.ceil C ≤ n → C / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := fun n hn ↦ by
    have hCn : C ≤ ((n + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil C, (Nat.cast_le.mpr hn : (Nat.ceil C : ℝ) ≤ n)]
    have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [div_le_one (by positivity)]; nlinarith
  have hmul_le : ∀ n : ℕ, (n : ℝ) * (C / ((n + 1 : ℕ) : ℝ) ^ 2) ≤ C / ((n + 1 : ℕ) : ℝ) :=
    fun n ↦ by
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      calc (n : ℝ) * (C / ((n + 1 : ℕ) : ℝ) ^ 2)
          ≤ ((n + 1 : ℕ) : ℝ) * (C / ((n + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
        _ = C / ((n + 1 : ℕ) : ℝ) := by field_simp [hn1_pos.ne']
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (Nat.ceil C)] with n hn
      have hbern := one_add_mul_le_pow (a := -(C / ((n + 1 : ℕ) : ℝ) ^ 2))
        (by linarith [hdiv_le1 n hn]) n
      calc 1 - C / ((n + 1 : ℕ) : ℝ)
          ≤ 1 + (n : ℝ) * -(C / ((n + 1 : ℕ) : ℝ) ^ 2) := by linarith [hmul_le n]
        _ ≤ (1 + -(C / ((n + 1 : ℕ) : ℝ) ^ 2)) ^ n := hbern
        _ = (1 - C / ((n + 1 : ℕ) : ℝ) ^ 2) ^ n := by ring
    · filter_upwards [Filter.eventually_ge_atTop (Nat.ceil C)] with n hn
      exact pow_le_one₀ (by linarith [hdiv_le1 n hn])
        (by linarith [show 0 ≤ C / ((n + 1 : ℕ) : ℝ) ^ 2 by positivity])
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim ?_ ?_
    · filter_upwards with n
      exact one_le_pow₀ (by linarith [show 0 ≤ C / ((n + 1 : ℕ) : ℝ) ^ 2 by positivity])
    · filter_upwards with n
      have h1 : 1 + C / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp (C / ((n + 1 : ℕ) : ℝ) ^ 2) := by
        linarith [Real.add_one_le_exp (C / ((n + 1 : ℕ) : ℝ) ^ 2)]
      have h2 := pow_le_pow_left₀ (by positivity) h1 n
      rw [← Real.exp_nat_mul] at h2
      exact h2.trans (Real.exp_le_exp.mpr (hmul_le n))

private lemma exp_I_mul_neg_pi : Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]
  simp

private lemma linkDetRealFactor_bzEdge (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hh : c.h₀ ≠ 0) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0) :
    let kMax := Real.pi / (2 * c.h₀)
    let kMin := -(Real.pi / (2 * c.h₀))
    linkDetRealFactor (evenLower2D c kMax) (oddLower2D c kMax)
      (evenLower2D c kMin) (oddLower2D c kMin) ((kMin * c.h₀ - kMax * c.h₀) / 2) = -1 := by
  intro kMax kMin
  have h1 := wilsonLinkMat_kresling_bzEdge c hm hj hh hκ₁ hκ₂ hγ
  have hdet1 : (wilsonLinkMat (kreslingLowerBlochFrameCont c kMax)
      (kreslingLowerBlochFrameCont c kMin)).det = 1 := by
    rw [h1, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_sub,
      mul_neg, neg_neg]
    split_ifs <;> norm_num
  have hdet2 : (wilsonLinkMat (kreslingLowerBlochFrameCont c kMax)
      (kreslingLowerBlochFrameCont c kMin)).det =
      Complex.exp (Complex.I * ((kMin * c.h₀ - kMax * c.h₀ : ℝ) : ℂ)) *
        ((linkDetRealFactor (evenLower2D c kMax) (oddLower2D c kMax)
          (evenLower2D c kMin) (oddLower2D c kMin) ((kMin * c.h₀ - kMax * c.h₀) / 2) : ℝ) : ℂ) := by
    rw [kreslingLowerBlochFrameCont_eq_blochFrameOf2D,
      kreslingLowerBlochFrameCont_eq_blochFrameOf2D]
    exact wilsonLinkMat_blochFrameOf2D_det c kMax kMin
      (evenLower2D c kMax) (oddLower2D c kMax) (evenLower2D c kMin) (oddLower2D c kMin)
  have hexp : Complex.exp (Complex.I * ((kMin * c.h₀ - kMax * c.h₀ : ℝ) : ℂ)) = -1 := by
    rw [show kMin * c.h₀ - kMax * c.h₀ = -Real.pi by dsimp [kMin, kMax]; field_simp [hh]; ring]
    exact exp_I_mul_neg_pi
  rw [hdet1, hexp] at hdet2
  exact Complex.ofReal_injective (by push_cast; linear_combination hdet2)

private lemma bzGridPoint_wrap_mul_h₀ (c : AlternatingChainParams) (hh : c.h₀ ≠ 0) (N_k : ℕ) :
    bzGridPoint c (N_k + 1) (Fin.last N_k) * c.h₀ =
      Real.pi / 2 - Real.pi / ((N_k + 1 : ℕ) : ℝ) ∧
    bzGridPoint c (N_k + 1) (Fin.last N_k + 1) * c.h₀ = -(Real.pi / 2) := by
  have hN1 : ((N_k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h0 : (Fin.last N_k + 1 : Fin (N_k + 1)) = 0 := by
    ext
    change (N_k + 1 % (N_k + 1)) % (N_k + 1) = 0
    rcases N_k with _ | n
    · simp
    · rw [Nat.mod_eq_of_lt (by omega : 1 < n + 1 + 1), Nat.mod_self]
  have h1 := bzGridPoint_mul_h₀ c hh (N_k + 1) (Fin.last N_k)
  rw [Fin.val_last] at h1
  have h2 := bzGridPoint_mul_h₀ c hh (N_k + 1) 0
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_div, add_zero] at h2
  refine ⟨?_, by rw [h0, h2]⟩
  rw [h1]; push_cast; field_simp [hN1]; ring

private lemma tendsto_wrap_linkDetRealFactor (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hh : c.h₀ ≠ 0) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) :
    Filter.Tendsto (fun N_k : ℕ ↦
      let k₁ := bzGridPoint c (N_k + 1) (Fin.last N_k)
      let k₂ := bzGridPoint c (N_k + 1) (Fin.last N_k + 1)
      linkDetRealFactor (evenLower2D c k₁) (oddLower2D c k₁)
        (evenLower2D c k₂) (oddLower2D c k₂) ((k₂ * c.h₀ - k₁ * c.h₀) / 2))
      Filter.atTop (nhds (-1)) := by
  set kMax := Real.pi / (2 * c.h₀)
  set kMin := -(Real.pi / (2 * c.h₀))
  have hk2_eq : ∀ N_k : ℕ, bzGridPoint c (N_k + 1) (Fin.last N_k + 1) = kMin := fun N_k ↦ by
    calc bzGridPoint c (N_k + 1) (Fin.last N_k + 1)
        = (bzGridPoint c (N_k + 1) (Fin.last N_k + 1) * c.h₀) / c.h₀ := by field_simp [hh]
      _ = kMin := by rw [(bzGridPoint_wrap_mul_h₀ c hh N_k).2]; dsimp [kMin]; ring
  have hk1_eq : ∀ N_k : ℕ, bzGridPoint c (N_k + 1) (Fin.last N_k) =
      kMax - Real.pi / (((N_k + 1 : ℕ) : ℝ) * c.h₀) := fun N_k ↦ by
    calc bzGridPoint c (N_k + 1) (Fin.last N_k)
        = (bzGridPoint c (N_k + 1) (Fin.last N_k) * c.h₀) / c.h₀ := by field_simp [hh]
      _ = kMax - Real.pi / (((N_k + 1 : ℕ) : ℝ) * c.h₀) := by
          rw [(bzGridPoint_wrap_mul_h₀ c hh N_k).1]; dsimp [kMax]; ring
  have hk1_lim : Filter.Tendsto (fun N_k : ℕ ↦ bzGridPoint c (N_k + 1) (Fin.last N_k))
      Filter.atTop (nhds kMax) := by
    have h1 : Filter.Tendsto (fun N_k : ℕ ↦ ((N_k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
    have hinv : Filter.Tendsto (fun N_k : ℕ ↦ Real.pi / (((N_k + 1 : ℕ) : ℝ) * c.h₀))
        Filter.atTop (nhds 0) := by
      simpa [div_div] using ((tendsto_const_nhds (x := Real.pi)).div_atTop h1).div_const c.h₀
    simpa [hk1_eq] using (tendsto_const_nhds (x := kMax)).sub hinv
  have hkMax_cos : -1 < Real.cos (kMax * c.h₀) := by
    rw [show kMax * c.h₀ = Real.pi / 2 by dsimp [kMax]; field_simp [hh], Real.cos_pi_div_two]
    norm_num
  have he_cont := evenLower2D_differentiableAt c hm hj hκ₂ hγ hdet kMax hkMax_cos
  have ho_cont := oddLower2D_differentiableAt c hm hj hκ₁ hγ hdet kMax hkMax_cos
  have he1_lim := he_cont.1.continuousAt.tendsto.comp hk1_lim
  have he2_lim := he_cont.2.continuousAt.tendsto.comp hk1_lim
  have ho1_lim := ho_cont.1.continuousAt.tendsto.comp hk1_lim
  have ho2_lim := ho_cont.2.continuousAt.tendsto.comp hk1_lim
  have hδ_lim : Filter.Tendsto (fun N_k : ℕ ↦
      (kMin * c.h₀ - bzGridPoint c (N_k + 1) (Fin.last N_k) * c.h₀) / 2)
      Filter.atTop (nhds ((kMin * c.h₀ - kMax * c.h₀) / 2)) :=
    (tendsto_const_nhds.sub (hk1_lim.mul_const c.h₀)).div_const 2
  have hlim :=
    ((((Real.continuous_cos.tendsto _).comp hδ_lim).pow 2).mul
      ((he1_lim.mul_const (evenLower2D c kMin).1).add
        (he2_lim.mul_const (evenLower2D c kMin).2))).mul
      ((ho1_lim.mul_const (oddLower2D c kMin).1).add
        (ho2_lim.mul_const (oddLower2D c kMin).2)) |>.add
    (((((Real.continuous_sin.tendsto _).comp hδ_lim).pow 2).mul
      ((he1_lim.mul_const (oddLower2D c kMin).1).sub
        (he2_lim.mul_const (oddLower2D c kMin).2))).mul
      ((ho1_lim.mul_const (evenLower2D c kMin).1).sub
        (ho2_lim.mul_const (evenLower2D c kMin).2)))
  have hedge := linkDetRealFactor_bzEdge c hm hj hh hκ₁ hκ₂ hγ
  convert hlim using 1
  · funext N_k; dsimp only [linkDetRealFactor, Function.comp_apply]; rw [hk2_eq N_k]
  · rw [← hedge]; rfl

private lemma interior_linkDetRealFactor_bounds (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hh : c.h₀ ≠ 0) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N_k : ℕ) (j : Fin N_k),
      let k₁ := bzGridPoint c (N_k + 1) (Fin.castSucc j)
      let k₂ := bzGridPoint c (N_k + 1) (Fin.castSucc j + 1)
      1 - C / ((N_k + 1 : ℕ) : ℝ) ^ 2 ≤
        linkDetRealFactor (evenLower2D c k₁) (oddLower2D c k₁)
          (evenLower2D c k₂) (oddLower2D c k₂) ((k₂ * c.h₀ - k₁ * c.h₀) / 2) ∧
      linkDetRealFactor (evenLower2D c k₁) (oddLower2D c k₁)
          (evenLower2D c k₂) (oddLower2D c k₂) ((k₂ * c.h₀ - k₁ * c.h₀) / 2) ≤
        1 + C / ((N_k + 1 : ℕ) : ℝ) ^ 2 := by
  set a := -(Real.pi / (2 * |c.h₀|))
  set b := Real.pi / (2 * |c.h₀|)
  have hcos_s : ∀ k ∈ Set.Icc a b, -1 < Real.cos (k * c.h₀) :=
    fun k hk ↦ bz_Icc_cos_gt_neg_one c hh k hk
  obtain ⟨_, _, hde, hce⟩ := hasDerivAt_evenLower2D c hm hj hκ₂ hγ hdet
  obtain ⟨_, _, hdo, hco⟩ := hasDerivAt_oddLower2D c hm hj hκ₁ hγ hdet
  obtain ⟨Le1, _, hLe1⟩ := lipschitz_on_Icc_of_hasDerivAt
    (fun k hk ↦ (hde k (hcos_s k hk)).1) (hce (Set.Icc a b) hcos_s).1
  obtain ⟨Le2, _, hLe2⟩ := lipschitz_on_Icc_of_hasDerivAt
    (fun k hk ↦ (hde k (hcos_s k hk)).2) (hce (Set.Icc a b) hcos_s).2
  obtain ⟨Lo1, _, hLo1⟩ := lipschitz_on_Icc_of_hasDerivAt
    (fun k hk ↦ (hdo k (hcos_s k hk)).1) (hco (Set.Icc a b) hcos_s).1
  obtain ⟨Lo2, _, hLo2⟩ := lipschitz_on_Icc_of_hasDerivAt
    (fun k hk ↦ (hdo k (hcos_s k hk)).2) (hco (Set.Icc a b) hcos_s).2
  set L := max (max Le1 Le2) (max Lo1 Lo2)
  set C : ℝ := 2 * L ^ 2 * (Real.pi / |c.h₀|) ^ 2 + 2 * (Real.pi / 2) ^ 2
  have hL : Le1 ≤ L ∧ Le2 ≤ L ∧ Lo1 ≤ L ∧ Lo2 ≤ L :=
    ⟨le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  refine ⟨C, by positivity, fun N_k j ↦ ?_⟩
  dsimp only
  set k₁ := bzGridPoint c (N_k + 1) (Fin.castSucc j)
  set k₂ := bzGridPoint c (N_k + 1) (Fin.castSucc j + 1)
  have hk₁_mem : k₁ ∈ Set.Icc a b := bzGridPoint_mem_Icc_abs c hh (N_k + 1) (Fin.castSucc j)
  have hk₂_mem : k₂ ∈ Set.Icc a b := bzGridPoint_mem_Icc_abs c hh (N_k + 1) (Fin.castSucc j + 1)
  have hdiff := bzGridPoint_succ_sub c hh N_k j
  set d := Real.pi / (((N_k + 1 : ℕ) : ℝ) * |c.h₀|)
  have hd_abs : |k₁ - k₂| = d := by
    rw [abs_sub_comm, hdiff, abs_div, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by positivity : (0 : ℝ) < ((N_k + 1 : ℕ) : ℝ))]
  have hδ_eq : (k₂ * c.h₀ - k₁ * c.h₀) / 2 = Real.pi / (2 * ((N_k + 1 : ℕ) : ℝ)) := by
    rw [← sub_mul, hdiff]; field_simp [hh]
  have hd_nn : 0 ≤ d := by positivity
  have hK_eq : 2 * L ^ 2 * d ^ 2 + 2 * ((k₂ * c.h₀ - k₁ * c.h₀) / 2) ^ 2 =
      C / ((N_k + 1 : ℕ) : ℝ) ^ 2 := by rw [hδ_eq]; dsimp only [C, d]; ring
  have hbounds := linkDetRealFactor_interior_bounds
    (δ := (k₂ * c.h₀ - k₁ * c.h₀) / 2) (L := L)
    (evenLower2D_sq_sum c hm hj hκ₂ hγ k₁ (hcos_s k₁ hk₁_mem))
    (evenLower2D_sq_sum c hm hj hκ₂ hγ k₂ (hcos_s k₂ hk₂_mem))
    (oddLower2D_sq_sum c hm hj hκ₁ hγ k₁ (hcos_s k₁ hk₁_mem))
    (oddLower2D_sq_sum c hm hj hκ₁ hγ k₂ (hcos_s k₂ hk₂_mem))
    ((hLe1 k₁ hk₁_mem k₂ hk₂_mem).trans (hd_abs ▸ mul_le_mul_of_nonneg_right hL.1 hd_nn))
    ((hLe2 k₁ hk₁_mem k₂ hk₂_mem).trans (hd_abs ▸ mul_le_mul_of_nonneg_right hL.2.1 hd_nn))
    ((hLo1 k₁ hk₁_mem k₂ hk₂_mem).trans (hd_abs ▸ mul_le_mul_of_nonneg_right hL.2.2.1 hd_nn))
    ((hLo2 k₁ hk₁_mem k₂ hk₂_mem).trans (hd_abs ▸ mul_le_mul_of_nonneg_right hL.2.2.2 hd_nn))
  rwa [hd_abs, hK_eq] at hbounds

private lemma tendsto_interior_prod_one (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hh : c.h₀ ≠ 0) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) :
    Filter.Tendsto (fun N_k : ℕ ↦
      ∏ j : Fin N_k,
        let k₁ := bzGridPoint c (N_k + 1) (Fin.castSucc j)
        let k₂ := bzGridPoint c (N_k + 1) (Fin.castSucc j + 1)
        linkDetRealFactor (evenLower2D c k₁) (oddLower2D c k₁)
          (evenLower2D c k₂) (oddLower2D c k₂) ((k₂ * c.h₀ - k₁ * c.h₀) / 2))
      Filter.atTop (nhds 1) := by
  obtain ⟨C, hC_nn, hfactor_bounds⟩ :=
    interior_linkDetRealFactor_bounds c hm hj hh hκ₁ hκ₂ hγ hdet
  obtain ⟨hlo_lim, hhi_lim⟩ := tendsto_pow_bounds_one C hC_nn
  have hbase_nn_of : ∀ N_k : ℕ, Nat.ceil C ≤ N_k → 0 ≤ 1 - C / ((N_k + 1 : ℕ) : ℝ) ^ 2 :=
    fun N_k hN ↦ by
      have hCn : C ≤ ((N_k + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.le_ceil C, (Nat.cast_le.mpr hN : (Nat.ceil C : ℝ) ≤ N_k)]
      have hge1 : (1 : ℝ) ≤ ((N_k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have : C / ((N_k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (Nat.ceil C)] with N_k hN
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin N_k)))
        (fun _ _ ↦ hbase_nn_of N_k hN) (fun j _ ↦ (hfactor_bounds N_k j).1)
  · filter_upwards [Filter.eventually_ge_atTop (Nat.ceil C)] with N_k hN
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin N_k)))
        (fun j _ ↦ (hbase_nn_of N_k hN).trans (hfactor_bounds N_k j).1)
        (fun j _ ↦ (hfactor_bounds N_k j).2)

/-- **Convergence of the Unmodified Discrete Wilson-Loop Determinant to `-1`**: for any
admissible alternating-chirality Kresling chain with `γ ≠ 0`, the unmodified discrete Wilson-loop
determinants of both the lower and upper two-band Bloch eigenframes converge to `-1` as the
Brillouin-zone mesh `N_k → ∞`. -/
theorem tendsto_wilsonLoopProd_kresling_det (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hh : c.h₀ ≠ 0) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) :
    Filter.Tendsto
        (fun N_k : ℕ ↦ (wilsonLoopProd (kreslingLowerBlochFrame c (N_k + 1))).det)
        Filter.atTop (nhds (-1)) ∧
      Filter.Tendsto
        (fun N_k : ℕ ↦ (wilsonLoopProd (kreslingUpperBlochFrame c (N_k + 1))).det)
        Filter.atTop (nhds (-1)) := by
  have hlo : Filter.Tendsto
      (fun N_k : ℕ ↦ (wilsonLoopProd (kreslingLowerBlochFrame c (N_k + 1))).det)
      Filter.atTop (nhds (-1)) := by
    have hprod_real : Filter.Tendsto (fun N_k : ℕ ↦
        ∏ m : Fin (N_k + 1),
          let k₁ := bzGridPoint c (N_k + 1) m
          let k₂ := bzGridPoint c (N_k + 1) (m + 1)
          linkDetRealFactor (evenLower2D c k₁) (oddLower2D c k₁)
            (evenLower2D c k₂) (oddLower2D c k₂) ((k₂ * c.h₀ - k₁ * c.h₀) / 2))
        Filter.atTop (nhds (-1)) := by
      have hmul := (tendsto_interior_prod_one c hm hj hh hκ₁ hκ₂ hγ hdet).mul
        (tendsto_wrap_linkDetRealFactor c hm hj hh hκ₁ hκ₂ hγ hdet)
      rw [one_mul] at hmul
      convert hmul using 1
      funext N_k; exact Fin.prod_univ_castSucc _
    have hcast := (Complex.continuous_ofReal.tendsto (-1 : ℝ)).comp hprod_real
    convert hcast using 1
    · funext N_k; exact wilsonLoopProd_kreslingLower_det c (N_k + 1)
    · simp
  refine ⟨hlo, ?_⟩
  convert hlo using 1
  funext N_k; rw [wilsonLoopProd_kreslingUpper_eq_lower]

/-- **Exact Discrete Quantization `φ_{1,2} = φ_{3,4} = π`**: for any admissible Kresling chain
with `γ ≠ 0`, for all sufficiently fine Brillouin-zone meshes `N_k + 1`, the unmodified discrete
Wilson-loop determinant is strictly negative real, its principal argument and `zakPhaseTwoBand` are
identically `π`, and `exp(i φ_{1,2}) = exp(i φ_{3,4}) = -1`. -/
theorem zakPhaseTwoBand_kresling_eventually_eq_pi (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hh : c.h₀ ≠ 0) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) :
    ∀ᶠ N_k : ℕ in Filter.atTop,
      (wilsonLoopProd (kreslingLowerBlochFrame c (N_k + 1))).det.re < 0 ∧
      Complex.arg (wilsonLoopProd (kreslingLowerBlochFrame c (N_k + 1))).det = Real.pi ∧
      Complex.arg (wilsonLoopProd (kreslingUpperBlochFrame c (N_k + 1))).det = Real.pi ∧
      zakPhaseTwoBand (kreslingLowerBlochFrame c (N_k + 1)) = Real.pi ∧
      zakPhaseTwoBand (kreslingUpperBlochFrame c (N_k + 1)) = Real.pi ∧
      Complex.exp (Complex.I * (zakPhaseTwoBand (kreslingLowerBlochFrame c (N_k + 1)) : ℂ)) = -1 ∧
      Complex.exp (Complex.I * (zakPhaseTwoBand (kreslingUpperBlochFrame c (N_k + 1)) : ℂ)) =
        -1 := by
  have hlim := (tendsto_wilsonLoopProd_kresling_det c hm hj hh hκ₁ hκ₂ hγ hdet).1
  have hre_lim : Filter.Tendsto
      (fun N_k : ℕ ↦ (wilsonLoopProd (kreslingLowerBlochFrame c (N_k + 1))).det.re)
      Filter.atTop (nhds (-1 : ℝ)) := by
    simpa only [Function.comp_def, Complex.neg_re, Complex.one_re] using
      ((Complex.continuous_re.tendsto (-1 : ℂ)).comp hlim)
  filter_upwards [hre_lim.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with N_k hre
  have him := wilsonLoopProd_kresling_det_im c (N_k + 1)
  have harg_lo : Complex.arg (wilsonLoopProd (kreslingLowerBlochFrame c (N_k + 1))).det =
      Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre, him.1⟩
  have harg_up : Complex.arg (wilsonLoopProd (kreslingUpperBlochFrame c (N_k + 1))).det =
      Real.pi := by rw [wilsonLoopProd_kreslingUpper_eq_lower]; exact harg_lo
  have hzak_lo : zakPhaseTwoBand (kreslingLowerBlochFrame c (N_k + 1)) = Real.pi := by
    simp only [zakPhaseTwoBand, Complex.arg_eq_pi_iff] at harg_lo ⊢
    exact ⟨by simpa using hre, by simpa using him.1⟩
  have hzak_up : zakPhaseTwoBand (kreslingUpperBlochFrame c (N_k + 1)) = Real.pi := by
    simpa only [zakPhaseTwoBand, wilsonLoopProd_kreslingUpper_eq_lower] using hzak_lo
  have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 :=
    mul_comm Complex.I (Real.pi : ℂ) ▸ Complex.exp_pi_mul_I
  exact ⟨hre, harg_lo, harg_up, hzak_lo, hzak_up,
    by rw [hzak_lo]; exact hexp_pi, by rw [hzak_up]; exact hexp_pi⟩

private lemma paperChain_zakParams :
    0 < paperChain.m ∧ 0 < paperChain.j ∧ paperChain.h₀ ≠ 0 ∧
      0 < paperChain.κ₁ ∧ 0 < paperChain.κ₂ ∧ paperChain.γ ≠ 0 ∧
      paperChain.γ ^ 2 < paperChain.κ₁ * paperChain.κ₂ := by
  have h11 := stiffnessCoeff11_paperTrussCell_mem; have h12 := stiffnessCoeff12_paperTrussCell_mem
  have h22 := stiffnessCoeff22_paperTrussCell_mem
  refine ⟨by rw [paperChain_m]; norm_num, by rw [paperChain_j]; norm_num,
    by rw [paperChain_h₀]; norm_num, by rw [paperChain_κ₁]; linarith [h11.1],
    by rw [paperChain_κ₂]; linarith [h22.1], paperChain_gamma_ne_zero, ?_⟩
  rw [paperChain_γ, paperChain_κ₁, paperChain_κ₂]; nlinarith [h11.1, h12.1, h12.2, h22.1]

/-- **Concrete Instantiation on `paperChain` (Tables I–II, Fig. 2(b))**: the Tables I–II Kresling
origami chain satisfies both `det 𝒲_loop → -1` and exact discrete Zak-phase quantization
`zakPhaseTwoBand = π`, `exp(i φ_{1,2}) = exp(i φ_{3,4}) = -1` for all sufficiently fine meshes. -/
theorem zakPhaseTwoBand_paperChain_eq_pi :
    (Filter.Tendsto
        (fun N_k : ℕ ↦ (wilsonLoopProd (kreslingLowerBlochFrame paperChain (N_k + 1))).det)
        Filter.atTop (nhds (-1)) ∧
      Filter.Tendsto
        (fun N_k : ℕ ↦ (wilsonLoopProd (kreslingUpperBlochFrame paperChain (N_k + 1))).det)
        Filter.atTop (nhds (-1))) ∧
    (∀ᶠ N_k : ℕ in Filter.atTop,
      (wilsonLoopProd (kreslingLowerBlochFrame paperChain (N_k + 1))).det.re < 0 ∧
      Complex.arg (wilsonLoopProd (kreslingLowerBlochFrame paperChain (N_k + 1))).det = Real.pi ∧
      Complex.arg (wilsonLoopProd (kreslingUpperBlochFrame paperChain (N_k + 1))).det = Real.pi ∧
      zakPhaseTwoBand (kreslingLowerBlochFrame paperChain (N_k + 1)) = Real.pi ∧
      zakPhaseTwoBand (kreslingUpperBlochFrame paperChain (N_k + 1)) = Real.pi ∧
      Complex.exp
        (Complex.I * (zakPhaseTwoBand (kreslingLowerBlochFrame paperChain (N_k + 1)) : ℂ)) = -1 ∧
      Complex.exp
        (Complex.I * (zakPhaseTwoBand (kreslingUpperBlochFrame paperChain (N_k + 1)) : ℂ)) =
        -1) := by
  obtain ⟨hm, hj, hh, hκ₁, hκ₂, hγ, hdet⟩ := paperChain_zakParams
  exact ⟨tendsto_wilsonLoopProd_kresling_det paperChain hm hj hh hκ₁ hκ₂ hγ hdet,
    zakPhaseTwoBand_kresling_eventually_eq_pi paperChain hm hj hh hκ₁ hκ₂ hγ hdet⟩

/-- **Upper- and Lower-Band Stepwise Zak-Phase Sum Equality**: for every `N_k ≥ 1`, the corrected
Eq. (11) stepwise sum `zakPhaseTwoBandSum` of the upper eigenframe coincides with that of the lower
eigenframe. -/
theorem zakPhaseTwoBandSum_kreslingUpper_eq_lower (c : AlternatingChainParams)
    (N_k : ℕ) [NeZero N_k] :
    zakPhaseTwoBandSum (kreslingUpperBlochFrame c N_k) =
      zakPhaseTwoBandSum (kreslingLowerBlochFrame c N_k) := by
  simp only [zakPhaseTwoBandSum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [kreslingUpperBlochFrame_eq_cont, kreslingUpperBlochFrame_eq_cont,
    kreslingLowerBlochFrame_eq_cont, kreslingLowerBlochFrame_eq_cont,
    wilsonLinkMat_kreslingUpper_eq_lower]

private lemma log_im_exp_I_mul_ofReal {θ r : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hr : 0 < r) :
    (Complex.log (Complex.exp (Complex.I * (θ : ℂ)) * (r : ℂ))).im = θ := by
  rw [Complex.log_im, Complex.arg_mul_real hr, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I,
    Complex.arg_cos_add_sin_mul_I hθ]

/-- **Exact Discrete Quantization of Corrected Eq. (11) (`zakPhaseTwoBandSum = -π`)**: for any
admissible Kresling chain with `γ ≠ 0`, for all sufficiently fine Brillouin-zone meshes `N_k + 1`,
every interior step contributes `+π / (N_k + 1)` and the Brillouin-zone wrap step contributes
`+π / (N_k + 1)` (after factoring out the sign flip `-1` across the zone edge), giving
`zakPhaseTwoBandSum = -π` and `exp(i φ_{1,2}) = exp(i φ_{3,4}) = -1` for both band pairs. -/
theorem zakPhaseTwoBandSum_kresling_eventually_eq_neg_pi (c : AlternatingChainParams)
    (hm : 0 < c.m) (hj : 0 < c.j) (hh : c.h₀ ≠ 0) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂)
    (hγ : c.γ ≠ 0) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) :
    ∀ᶠ N_k : ℕ in Filter.atTop,
      zakPhaseTwoBandSum (kreslingLowerBlochFrame c (N_k + 1)) = -Real.pi ∧
      zakPhaseTwoBandSum (kreslingUpperBlochFrame c (N_k + 1)) = -Real.pi ∧
      Complex.exp
        (Complex.I * (zakPhaseTwoBandSum (kreslingLowerBlochFrame c (N_k + 1)) : ℂ)) = -1 ∧
      Complex.exp
        (Complex.I * (zakPhaseTwoBandSum (kreslingUpperBlochFrame c (N_k + 1)) : ℂ)) = -1 := by
  obtain ⟨C, hC_nn, hfactor_bounds⟩ :=
    interior_linkDetRealFactor_bounds c hm hj hh hκ₁ hκ₂ hγ hdet
  have hwrap_neg : ∀ᶠ N_k : ℕ in Filter.atTop,
      let k₁ := bzGridPoint c (N_k + 1) (Fin.last N_k)
      let k₂ := bzGridPoint c (N_k + 1) (Fin.last N_k + 1)
      linkDetRealFactor (evenLower2D c k₁) (oddLower2D c k₁)
        (evenLower2D c k₂) (oddLower2D c k₂) ((k₂ * c.h₀ - k₁ * c.h₀) / 2) < 0 :=
    (tendsto_wrap_linkDetRealFactor c hm hj hh hκ₁ hκ₂ hγ hdet).eventually
      (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  filter_upwards [Filter.eventually_ge_atTop (max 1 (Nat.ceil C)), hwrap_neg] with N_k hN hw_neg
  have hN1_pos : (0 : ℝ) < ((N_k + 1 : ℕ) : ℝ) := by positivity
  have hN1_ge2 : (2 : ℝ) ≤ ((N_k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (le_trans (le_max_left _ _) hN)
  set θ : ℝ := Real.pi / ((N_k + 1 : ℕ) : ℝ)
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hθ_pos : 0 < θ := div_pos Real.pi_pos hN1_pos
    have hθ_le : θ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hN1_ge2
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hC_lt : C < ((N_k + 1 : ℕ) : ℝ) ^ 2 := by
    have hlt : C < ((N_k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil C, (Nat.cast_le.mpr (le_trans (le_max_right _ _) hN) :
        (Nat.ceil C : ℝ) ≤ N_k)]
    nlinarith
  have hinterior : ∀ j : Fin N_k,
      (Complex.log (wilsonLinkMat (kreslingLowerBlochFrame c (N_k + 1) (Fin.castSucc j))
        (kreslingLowerBlochFrame c (N_k + 1)
          ⟨((Fin.castSucc j).val + 1) % (N_k + 1),
            Nat.mod_lt _ (NeZero.pos (N_k + 1))⟩)).det).im = θ := by
    intro j
    rw [kreslingLowerLink_det c (N_k + 1) (Fin.castSucc j)]
    have hθ_eq : bzGridPoint c (N_k + 1) (Fin.castSucc j + 1) * c.h₀ -
        bzGridPoint c (N_k + 1) (Fin.castSucc j) * c.h₀ = θ := by
      rw [← sub_mul, bzGridPoint_succ_sub c hh N_k j]; dsimp [θ]; field_simp [hh]
    have hr_pos : 0 < linkDetRealFactor
        (evenLower2D c (bzGridPoint c (N_k + 1) (Fin.castSucc j)))
        (oddLower2D c (bzGridPoint c (N_k + 1) (Fin.castSucc j)))
        (evenLower2D c (bzGridPoint c (N_k + 1) (Fin.castSucc j + 1)))
        (oddLower2D c (bzGridPoint c (N_k + 1) (Fin.castSucc j + 1))) (θ / 2) := by
      have hb := (hfactor_bounds N_k j).1
      rw [hθ_eq] at hb
      linarith [(div_lt_one (by positivity : (0 : ℝ) < ((N_k + 1 : ℕ) : ℝ) ^ 2)).mpr hC_lt]
    rw [hθ_eq]
    exact log_im_exp_I_mul_ofReal hθ_mem hr_pos
  have hwrap :
      (Complex.log (wilsonLinkMat (kreslingLowerBlochFrame c (N_k + 1) (Fin.last N_k))
        (kreslingLowerBlochFrame c (N_k + 1)
          ⟨((Fin.last N_k).val + 1) % (N_k + 1),
            Nat.mod_lt _ (NeZero.pos (N_k + 1))⟩)).det).im = θ := by
    rw [kreslingLowerLink_det c (N_k + 1) (Fin.last N_k)]
    obtain ⟨hk1, hk2⟩ := bzGridPoint_wrap_mul_h₀ c hh N_k
    have hθ_eq : bzGridPoint c (N_k + 1) (Fin.last N_k + 1) * c.h₀ -
        bzGridPoint c (N_k + 1) (Fin.last N_k) * c.h₀ = -Real.pi + θ := by dsimp [θ]; linarith
    set w := linkDetRealFactor (evenLower2D c (bzGridPoint c (N_k + 1) (Fin.last N_k)))
      (oddLower2D c (bzGridPoint c (N_k + 1) (Fin.last N_k)))
      (evenLower2D c (bzGridPoint c (N_k + 1) (Fin.last N_k + 1)))
      (oddLower2D c (bzGridPoint c (N_k + 1) (Fin.last N_k + 1)))
      ((bzGridPoint c (N_k + 1) (Fin.last N_k + 1) * c.h₀ -
        bzGridPoint c (N_k + 1) (Fin.last N_k) * c.h₀) / 2)
    have hfactor : Complex.exp (Complex.I * ((-Real.pi + θ : ℝ) : ℂ)) * (w : ℂ) =
        Complex.exp (Complex.I * (θ : ℂ)) * ((-w : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_mul_neg_pi]
      push_cast; ring
    rw [hθ_eq, hfactor]
    exact log_im_exp_I_mul_ofReal hθ_mem (neg_pos.mpr hw_neg)
  have hlo : zakPhaseTwoBandSum (kreslingLowerBlochFrame c (N_k + 1)) = -Real.pi := by
    rw [zakPhaseTwoBandSum, Fin.sum_univ_castSucc,
      Finset.sum_congr rfl fun j _ ↦ hinterior j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hwrap,
      show (N_k : ℝ) * θ + θ = Real.pi by dsimp [θ]; push_cast; field_simp [hN1_pos.ne']]
  have hup : zakPhaseTwoBandSum (kreslingUpperBlochFrame c (N_k + 1)) = -Real.pi := by
    rw [zakPhaseTwoBandSum_kreslingUpper_eq_lower, hlo]
  exact ⟨hlo, hup, by rw [hlo]; exact exp_I_mul_neg_pi, by rw [hup]; exact exp_I_mul_neg_pi⟩

/-- **Concrete Instantiation of Corrected Eq. (11) on `paperChain`**: the Tables I–II Kresling
origami chain satisfies `zakPhaseTwoBandSum = -π` and `exp(i φ_{1,2}) = exp(i φ_{3,4}) = -1` for
all sufficiently fine Brillouin-zone meshes `N_k + 1`. -/
theorem zakPhaseTwoBandSum_paperChain_eq_neg_pi :
    ∀ᶠ N_k : ℕ in Filter.atTop,
      zakPhaseTwoBandSum (kreslingLowerBlochFrame paperChain (N_k + 1)) = -Real.pi ∧
      zakPhaseTwoBandSum (kreslingUpperBlochFrame paperChain (N_k + 1)) = -Real.pi ∧
      Complex.exp
        (Complex.I * (zakPhaseTwoBandSum (kreslingLowerBlochFrame paperChain (N_k + 1)) : ℂ)) =
        -1 ∧
      Complex.exp
        (Complex.I * (zakPhaseTwoBandSum (kreslingUpperBlochFrame paperChain (N_k + 1)) : ℂ)) =
        -1 := by
  obtain ⟨hm, hj, hh, hκ₁, hκ₂, hγ, hdet⟩ := paperChain_zakParams
  exact zakPhaseTwoBandSum_kresling_eventually_eq_neg_pi paperChain hm hj hh hκ₁ hκ₂ hγ hdet

end DiscreteWilsonLoop

private lemma im_log_nn {x : ℝ} (hx : 0 ≤ x) : (Complex.log (x : ℂ)).im = 0 := by
  rw [Complex.log_im, Complex.arg_ofReal_of_nonneg hx]

private lemma im_log_neg {x : ℝ} (hx : x < 0) : (Complex.log (x : ℂ)).im = Real.pi := by
  rw [Complex.log_im, Complex.arg_ofReal_of_neg hx]

private lemma fin3_wrap :
    (⟨(↑(0 : Fin 3) + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 1 ∧
      (⟨(↑(1 : Fin 3) + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 2 ∧
      (⟨(↑(2 : Fin 3) + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 := ⟨rfl, rfl, rfl⟩

/-- **Source Erratum Disproof 1 (Literal Eq. (11) Violates Periodic Gauge Invariance)**:
placing the same-momentum norm `⟪U^q_k, U^q_k⟫` in the `(0, 0)` entry of `wilsonLinkMatLiteral`
while keeping `⟪U^{q+1}_k, U^{q+1}_{k+1}⟫` in `(1, 1)` breaks periodic `U(2)` gauge invariance:
flipping the sign of band `0` at site `1` of an orthonormal `3`-point frame `U`
(`G 1 = diag(-1, 1)`) preserves `zakPhaseTwoBand`, whereas `zakPhaseTwoBandLiteral` changes from
`0` to `-π`. -/
theorem zakPhaseTwoBandLiteral_not_gauge_inv :
    let U : Fin 3 → Fin 2 → Fin 2 → ℂ := ![
      ![![1, 0], ![0, 1]],
      ![![3 / 5, 4 / 5], ![-(4 / 5), 3 / 5]],
      ![![0, 1], ![-1, 0]]]
    let G : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![
      !![1, 0; 0, 1], !![-1, 0; 0, 1], !![1, 0; 0, 1]]
    (∀ m : Fin 3, wilsonLinkMat (U m) (U m) = 1) ∧
      (∀ m : Fin 3, (G m)ᴴ * G m = 1) ∧
      zakPhaseTwoBand (fun m ↦ gaugeTransformFrame (U m) (G m)) = zakPhaseTwoBand U ∧
      zakPhaseTwoBandLiteral U = 0 ∧
      zakPhaseTwoBandLiteral (fun m ↦ gaugeTransformFrame (U m) (G m)) = -Real.pi ∧
      zakPhaseTwoBandLiteral (fun m ↦ gaugeTransformFrame (U m) (G m)) ≠
        zakPhaseTwoBandLiteral U := by
  intro U G
  have hU : ∀ m : Fin 3, wilsonLinkMat (U m) (U m) = 1 := fun m ↦ by
    fin_cases m <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [wilsonLinkMat, U, Fin.sum_univ_two, map_ofNat] <;> norm_num
  have hG : ∀ m : Fin 3, (G m)ᴴ * G m = 1 := fun m ↦ by
    fin_cases m <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [G, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hd2 : (wilsonLinkMatLiteral (U 2) (U 0)).det = ((1 : ℝ) : ℂ) := by
    simp [wilsonLinkMatLiteral, U, Matrix.det_fin_two, Fin.sum_univ_two]
  have hlit_U : zakPhaseTwoBandLiteral U = 0 := by
    simp only [zakPhaseTwoBandLiteral, Fin.sum_univ_three]
    rw [fin3_wrap.1, fin3_wrap.2.1, fin3_wrap.2.2,
      show (wilsonLinkMatLiteral (U 0) (U 1)).det = ((31 / 25 : ℝ) : ℂ) by
        simp [wilsonLinkMatLiteral, U, Matrix.det_fin_two, Fin.sum_univ_two]; norm_num,
      show (wilsonLinkMatLiteral (U 1) (U 2)).det = ((29 / 25 : ℝ) : ℂ) by
        simp [wilsonLinkMatLiteral, U, Matrix.det_fin_two, Fin.sum_univ_two, map_ofNat]; norm_num,
      hd2, im_log_nn (by norm_num), im_log_nn (by norm_num), im_log_nn (by norm_num)]; ring
  have hUG : gaugeTransformFrame (U 0) (G 0) = U 0 ∧
      gaugeTransformFrame (U 1) (G 1) = ![![-(3 / 5), -(4 / 5)], ![-(4 / 5), 3 / 5]] ∧
      gaugeTransformFrame (U 2) (G 2) = U 2 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (ext a i; fin_cases a <;> fin_cases i <;> simp [gaugeTransformFrame, U, G, Fin.sum_univ_two])
  have hlit_UG : zakPhaseTwoBandLiteral (fun m ↦ gaugeTransformFrame (U m) (G m)) = -Real.pi := by
    simp only [zakPhaseTwoBandLiteral, Fin.sum_univ_three]
    rw [fin3_wrap.1, fin3_wrap.2.1, fin3_wrap.2.2, hUG.1, hUG.2.1, hUG.2.2,
      show (wilsonLinkMatLiteral (U 0)
          ![![-(3 / 5), -(4 / 5)], ![-(4 / 5), 3 / 5]]).det = ((-(1 / 25) : ℝ) : ℂ) by
        simp [wilsonLinkMatLiteral, U, Matrix.det_fin_two, Fin.sum_univ_two]; norm_num,
      show (wilsonLinkMatLiteral
          ![![-(3 / 5), -(4 / 5)], ![-(4 / 5), 3 / 5]] (U 2)).det = ((11 / 25 : ℝ) : ℂ) by
        simp [wilsonLinkMatLiteral, U, Matrix.det_fin_two, Fin.sum_univ_two, map_ofNat]; norm_num,
      hd2, im_log_neg (by norm_num), im_log_nn (by norm_num), im_log_nn (by norm_num)]; ring
  refine ⟨hU, hG, zakPhaseTwoBand_gauge_inv U G hG, hlit_U, hlit_UG, ?_⟩
  rw [hlit_U, hlit_UG]; exact neg_ne_zero.mpr Real.pi_ne_zero

/-- **Source Erratum Characterization (Literal Eq. (11) Drops Band `0`)**: on any two-band Bloch
frame with normalized first band (`∀ m, ⟪U^q_m, U^q_m⟫ = 1`) and vanishing adjacent inter-band
overlaps (`∀ m, a ≠ b → ⟪U_m a, U_{m+1} b⟫ = 0`), `zakPhaseTwoBandLiteral` drops band `0`
completely and reduces to the single-band Zak phase sum of band `1` alone. -/
theorem zakPhaseTwoBandLiteral_drops_first_band {N N_k : ℕ} [NeZero N_k]
    (U : Fin N_k → Fin 2 → Fin N → ℂ)
    (hnorm : ∀ m : Fin N_k, ∑ i : Fin N, star (U m 0 i) * U m 0 i = 1)
    (horth : ∀ m : Fin N_k, ∀ a b : Fin 2, a ≠ b →
      ∑ i : Fin N, star (U m a i) *
        U ⟨(m.val + 1) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩ b i = 0) :
    zakPhaseTwoBandLiteral U =
      -∑ m : Fin N_k,
        (Complex.log (∑ i : Fin N, star (U m 1 i) *
          U ⟨(m.val + 1) % N_k, Nat.mod_lt _ (NeZero.pos N_k)⟩ 1 i)).im := by
  simp only [zakPhaseTwoBandLiteral]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun m _ ↦ congrArg (fun z ↦ (Complex.log z).im) ?_)
  rw [Matrix.det_fin_two]
  simp only [wilsonLinkMatLiteral, Matrix.of_apply, and_self, ↓reduceIte,
    Fin.zero_ne_one.symm, and_false, false_and]
  rw [hnorm m, horth m 0 1 Fin.zero_ne_one, horth m 1 0 Fin.zero_ne_one.symm]; ring

/-- **Source Erratum Disproof 2 (Literal Eq. (11) Vanishes When Band `0` Winds by `π`)**:
on an explicit orthonormal `3`-point two-band frame `U` with constant band `1` (`![0, 0, 1]`)
whose band `0` winds by `π` (`arg(det 𝒲_loop) = π`, `zakPhaseTwoBand U = π`,
`zakPhaseTwoBandSum U = -π`, `exp(i φ) = -1`), literal Eq. (11) gives `0` (`exp(i φ_lit) = 1`). -/
theorem zakPhaseTwoBandLiteral_eq_zero_first_band_wind :
    let U : Fin 3 → Fin 2 → Fin 3 → ℂ := ![
      ![![1, 0, 0], ![0, 0, 1]],
      ![![3 / 5, 4 / 5, 0], ![0, 0, 1]],
      ![![-(3 / 5), 4 / 5, 0], ![0, 0, 1]]]
    (∀ m : Fin 3, wilsonLinkMat (U m) (U m) = 1) ∧ (∀ m : Fin 3, U m 1 = ![0, 0, 1]) ∧
      Complex.arg (wilsonLoopProd U).det = Real.pi ∧ zakPhaseTwoBand U = Real.pi ∧
      Complex.exp (Complex.I * (zakPhaseTwoBand U : ℂ)) = -1 ∧ zakPhaseTwoBandSum U = -Real.pi ∧
      Complex.exp (Complex.I * (zakPhaseTwoBandSum U : ℂ)) = -1 ∧
      zakPhaseTwoBandLiteral U = 0 := by
  intro U
  have hU : ∀ m : Fin 3, wilsonLinkMat (U m) (U m) = 1 := fun m ↦ by
    fin_cases m <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [wilsonLinkMat, U, Fin.sum_univ_three, map_ofNat] <;> norm_num
  have hU1 : ∀ m : Fin 3, U m 1 = ![0, 0, 1] := fun m ↦ by fin_cases m <;> rfl
  have hw01 : wilsonLinkMat (U 0) (U 1) = !![3 / 5, 0; 0, 1] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [wilsonLinkMat, U, Fin.sum_univ_three]
  have hw12 : wilsonLinkMat (U 1) (U 2) = !![7 / 25, 0; 0, 1] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [wilsonLinkMat, U, Fin.sum_univ_three, map_ofNat]; norm_num
  have hw20 : wilsonLinkMat (U 2) (U 0) = !![-(3 / 5), 0; 0, 1] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [wilsonLinkMat, U, Fin.sum_univ_three, map_ofNat]
  have hloop_det : (wilsonLoopProd U).det = ((-63 / 625 : ℝ) : ℂ) := by
    rw [wilsonLoopProd, foldl_mat2_det, Matrix.det_one, one_mul, List.map_ofFn, List.prod_ofFn]
    dsimp only [Function.comp_apply]
    rw [Fin.prod_univ_three, fin3_wrap.1, fin3_wrap.2.1, fin3_wrap.2.2, hw01, hw12, hw20]
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have harg : Complex.arg (wilsonLoopProd U).det = Real.pi := by
    rw [hloop_det]; exact Complex.arg_ofReal_of_neg (by norm_num)
  have hzak : zakPhaseTwoBand U = Real.pi := by
    rw [zakPhaseTwoBand, hloop_det, Complex.star_def, Complex.conj_ofReal]
    exact Complex.arg_ofReal_of_neg (by norm_num)
  have hsum : zakPhaseTwoBandSum U = -Real.pi := by
    simp only [zakPhaseTwoBandSum, Fin.sum_univ_three]
    rw [fin3_wrap.1, fin3_wrap.2.1, fin3_wrap.2.2, hw01, hw12, hw20]
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (3 / 5 * 1 - 0 * 0 : ℂ) = ((3 / 5 : ℝ) : ℂ) by norm_num,
      show (7 / 25 * 1 - 0 * 0 : ℂ) = ((7 / 25 : ℝ) : ℂ) by norm_num,
      show (-(3 / 5) * 1 - 0 * 0 : ℂ) = ((-(3 / 5) : ℝ) : ℂ) by norm_num,
      im_log_nn (by norm_num), im_log_nn (by norm_num), im_log_neg (by norm_num)]; ring
  have hnorm0 : ∀ m : Fin 3, ∑ i : Fin 3, star (U m 0 i) * U m 0 i = 1 := fun m ↦ by
    fin_cases m <;> simp [U, Fin.sum_univ_three, map_ofNat] <;> norm_num
  have horth : ∀ m : Fin 3, ∀ a b : Fin 2, a ≠ b →
      ∑ i : Fin 3, star (U m a i) *
        U ⟨(m.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ b i = 0 := fun m a b hab ↦ by
    fin_cases m <;> fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | simp [U, Fin.sum_univ_three]
  have hlit : zakPhaseTwoBandLiteral U = 0 := by
    rw [zakPhaseTwoBandLiteral_drops_first_band U hnorm0 horth]
    have hband1 : ∀ m m' : Fin 3, ∑ i : Fin 3, star (U m 1 i) * U m' 1 i = 1 := fun m m' ↦ by
      rw [hU1 m, hU1 m']; simp [Fin.sum_univ_three]
    simp_rw [hband1]; simp
  exact ⟨hU, hU1, harg, hzak, by rw [hzak, mul_comm]; exact Complex.exp_pi_mul_I,
    hsum, by rw [hsum]; exact exp_I_mul_neg_pi, hlit⟩

end Papers.arxiv_2303_04323

end
