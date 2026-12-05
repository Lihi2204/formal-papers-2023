module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Yao, Zekun Ye, "On the exact
   quantum query complexity of $\text{MOD}_m^n$ and $\text{EXACT}_{k,l}^n$", arXiv:2303.10935,
   https://arxiv.org/abs/2303.10935. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.QueryComplexity.SymmetricExactQuery
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-!
# Section 2 Preliminaries and Conjectures for `arXiv:2303.10935`

This module sets up the Section 2 definitions, unitary operators, Fourier basis states, and
projective POVM from Penghui Yao and Zekun Ye, *"On the exact quantum query complexity of
$\text{MOD}_m^n$ and $\text{EXACT}_{k,l}^n$"* (`arXiv:2303.10935`), together with Conjectures 1–4.

All definitions and theorems are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2303_10935.finZModEquiv`: canonical bijection `Fin n ≃ ZMod n` for `n ≥ 1`.
* `Papers.arxiv_2303_10935.theta`, `Papers.arxiv_2303_10935.fourierTransform`: angle
  `2π / n` and quantum Fourier transform `F_n`.
* `Papers.arxiv_2303_10935.hatOracle`, `Papers.arxiv_2303_10935.shiftUnitary`,
  `Papers.arxiv_2303_10935.shiftedOracle`: the Fourier-conjugated oracle `Ô_x`, cyclic shift
  `U_a`, and shifted oracle `O_{x, a}`.
* `Papers.arxiv_2303_10935.fourierKet`, `Papers.arxiv_2303_10935.fourierProj`,
  `Papers.arxiv_2303_10935.fourierPOVM`: the Fourier basis `|φ_k⟩` and projective POVM `{P_j}`.
* `Papers.arxiv_2303_10935.ConjectureMod`, `Papers.arxiv_2303_10935.ConjectureExactKL`,
  `Papers.arxiv_2303_10935.ConjectureSymmetricEvasive`,
  `Papers.arxiv_2303_10935.ConjectureSymmetricNonEvasive`: Conjectures 1–4.

## Main results

* `Papers.arxiv_2303_10935.hatOracle_ket`, `Papers.arxiv_2303_10935.shiftedOracle_ket`:
  phase-kickback formulas for `Ô_x` and `O_{x, a}`.
* `Papers.arxiv_2303_10935.inner_fourierKet`: orthonormality of `{|φ_k⟩}`.
-/

public section

namespace Papers.arxiv_2303_10935

open PaperLib PaperLib.QueryComplexity Cslib Cslib.BitString Cslib.Quantum Finset Matrix
open scoped ComplexOrder

/-! ### Canonical recalls of Section 2 query-model objects -/

/-- Canonical bijection `Fin n ≃ ZMod n` for positive `n`. -/
def finZModEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.1 : ZMod n)
  invFun b := ⟨b.val, b.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.2)
  right_inv b := ZMod.natCast_zmod_val b

@[simp]
theorem finZModEquiv_symm_val (n : ℕ) [NeZero n] (b : ZMod n) :
    ((finZModEquiv n).symm b).1 = b.val := by
  unfold finZModEquiv; rfl

/-- The angle `θ = 2π / n` from Section 2 (`R3.tex:350`). -/
noncomputable def theta (n : ℕ) : ℝ := 2 * Real.pi / (n : ℝ)

/-- Additive character identity `ZMod.stdAddChar b = exp (i * b * θ)`. -/
theorem stdAddChar_eq_exp_theta (n : ℕ) [NeZero n] (b : ZMod n) :
    ZMod.stdAddChar b = Complex.exp (Complex.I * (b.val : ℂ) * (theta n : ℂ)) := by
  have hb : b = ((b.val : ℤ) : ZMod n) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [hb, ZMod.stdAddChar_coe]
  congr 1
  simp only [theta, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, Int.cast_natCast]
  ring

/-- The quantum Fourier transform `F_n` on `ZMod n` (`R3.tex:352`). -/
noncomputable def fourierTransform (n : ℕ) [NeZero n] :
    EuclideanSpace ℂ (ZMod n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod n) :=
  qftEquiv n

/-- Equivalence separating the answer register `ZMod n` from `(Fin n, W)`. -/
private def ansEquiv (n : ℕ) (W : Type*) :
    (Fin n × ZMod n × W) ≃ (Fin n × W) × ZMod n where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun p := (p.1.1, p.2, p.1.2)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Equivalence separating the query-index register `Fin n` from `(ZMod n, W)`. -/
private def idxEquiv (n : ℕ) (W : Type*) :
    (Fin n × ZMod n × W) ≃ (ZMod n × W) × Fin n where
  toFun p := ((p.2.1, p.2.2), p.1)
  invFun p := (p.2, p.1.1, p.1.2)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

/-- The Fourier-conjugated oracle `Ô_x = (I ⊗ F_n) O_x (I ⊗ F_n†)` (`R3.tex:356`). -/
noncomputable def hatOracle {n : ℕ} [NeZero n] {W : Type*} [Fintype W] (x : BitString n) :
    ValueState (Fin n) (ZMod n) W ≃ₗᵢ[ℂ] ValueState (Fin n) (ZMod n) W :=
  let F := fiberUnitary (ansEquiv n W) (fun _ => fourierTransform n)
  (F.symm.trans (modAddOracle n x)).trans F

/-- Phase-kickback formula `Ô_x |j, b, w⟩ = exp (i b θ x_j) |j, b, w⟩` (`R3.tex:360`). -/
theorem hatOracle_ket {n : ℕ} [NeZero n] {W : Type*} [Fintype W] [DecidableEq W]
    (x : BitString n) (j : Fin n) (b : ZMod n) (w : W) :
    hatOracle x (ket (j, b, w)) =
      Complex.exp (Complex.I * (b.val : ℂ) * (theta n : ℂ) * (if x j then 1 else 0)) •
        ket (j, b, w) := by
  let F := fiberUnitary (ansEquiv n W) (fun _ => fourierTransform n)
  have hOhat : ∀ (ψ : ValueState (Fin n) (ZMod n) W) (i' : Fin n) (b' : ZMod n) (w' : W),
      (hatOracle x ψ).ofLp (i', b', w') =
        (if x i' then ZMod.stdAddChar b' else 1) * ψ.ofLp (i', b', w') := fun ψ i' b' w' => by
    change (F (modAddOracle n x (F.symm ψ))).ofLp (i', b', w') = _
    rw [fiberUnitary_apply]
    change (qftEquiv n (WithLp.toLp 2 fun a =>
        (modAddOracle n x (F.symm ψ)).ofLp (i', a, w'))).ofLp b' = _
    have hslice : (WithLp.toLp 2 fun a : ZMod n =>
        (modAddOracle n x (F.symm ψ)).ofLp (i', a, w')) =
        modAddStep n (x i') ((qftEquiv n).symm (WithLp.toLp 2 fun a => ψ.ofLp (i', a, w'))) := by
      ext a
      rw [WithLp.ofLp_toLp, modAddOracle_apply, modAddStep_apply, fiberUnitary_symm_apply]
      rfl
    rw [hslice, qft_modAddStep_qft_symm]
  ext ⟨i', b', w'⟩
  rw [hOhat, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases hp : (i', b', w') = (j, b, w)
  · obtain ⟨rfl, hb⟩ := Prod.mk.inj hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    simp only [↓reduceIte, mul_one]
    cases hx : x i'
    · simp
    · simp [stdAddChar_eq_exp_theta]
  · simp [hp]

/-- Cyclic shift permutation `U_a |i⟩ = |i + a⟩` on `Fin n` (identified with `ZMod n`,
`R3.tex:369`). -/
noncomputable def shiftUnitary (n : ℕ) [NeZero n] (a : ZMod n) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  permUnitary
    { toFun := fun i => (finZModEquiv n).symm (finZModEquiv n i + a)
      invFun := fun i => (finZModEquiv n).symm (finZModEquiv n i - a)
      left_inv := fun i => by simp
      right_inv := fun i => by simp }

theorem shiftUnitary_apply (n : ℕ) [NeZero n] (a : ZMod n)
    (ψ : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (shiftUnitary n a ψ).ofLp j =
      ψ.ofLp ((finZModEquiv n).symm (finZModEquiv n j - a)) := by
  simp [shiftUnitary, permUnitary_apply]

theorem shiftUnitary_ket (n : ℕ) [NeZero n] (a : ZMod n) (i : Fin n) :
    shiftUnitary n a (ket i) = ket ((finZModEquiv n).symm (finZModEquiv n i + a)) := by
  ext j
  rw [shiftUnitary_apply, ket_apply, ket_apply]
  by_cases hj : j = (finZModEquiv n).symm (finZModEquiv n i + a)
  · subst hj; simp
  · have hne : (finZModEquiv n).symm (finZModEquiv n j - a) ≠ i := fun h => by
      apply hj
      have := congrArg (finZModEquiv n) h
      simp only [Equiv.apply_symm_apply] at this
      have h1 : finZModEquiv n j = finZModEquiv n i + a := eq_add_of_sub_eq this
      exact (finZModEquiv n).injective (by simp [h1])
    simp [hj, hne]

/-- Cyclic shift `U_a |b⟩ = |b + a⟩` on the answer register `ZMod n` (`R3.tex:369`). -/
noncomputable def shiftAnswerUnitary (n : ℕ) [NeZero n] (a : ZMod n) :
    EuclideanSpace ℂ (ZMod n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod n) :=
  addStep a

/-- The shifted Fourier oracle `O_{x, a} = (U_a ⊗ I) Ô_x (U_{-a} ⊗ I)` (`R3.tex:373`). -/
noncomputable def shiftedOracle {n : ℕ} [NeZero n] {W : Type*} [Fintype W]
    (x : BitString n) (a : ZMod n) :
    ValueState (Fin n) (ZMod n) W ≃ₗᵢ[ℂ] ValueState (Fin n) (ZMod n) W :=
  let Ua := fiberUnitary (idxEquiv n W) (fun _ => shiftUnitary n a)
  let Uma := fiberUnitary (idxEquiv n W) (fun _ => shiftUnitary n (-a))
  (Uma.trans (hatOracle x)).trans Ua

/-- Phase-kickback formula `O_{x, a} |j, b, w⟩ = exp (i b θ x_{j - a}) |j, b, w⟩` (`R3.tex:377`). -/
theorem shiftedOracle_ket {n : ℕ} [NeZero n] {W : Type*} [Fintype W] [DecidableEq W]
    (x : BitString n) (a : ZMod n) (j : Fin n) (b : ZMod n) (w : W) :
    shiftedOracle x a (ket (j, b, w)) =
      Complex.exp (Complex.I * (b.val : ℂ) * (theta n : ℂ) *
          (if x ((finZModEquiv n).symm (finZModEquiv n j - a)) then 1 else 0)) •
        ket (j, b, w) := by
  let Ua := fiberUnitary (idxEquiv n W) (fun _ => shiftUnitary n a)
  let Uma := fiberUnitary (idxEquiv n W) (fun _ => shiftUnitary n (-a))
  have hUma : Uma (ket (j, b, w)) =
      ket ((finZModEquiv n).symm (finZModEquiv n j - a), b, w) := by
    ext ⟨i', b', w'⟩
    simp only [Uma, fiberUnitary_apply, idxEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    by_cases hbw : b' = b ∧ w' = w
    · obtain ⟨rfl, rfl⟩ := hbw
      have harg : (WithLp.toLp 2 fun i : Fin n =>
          (ket (j, b', w') : ValueState (Fin n) (ZMod n) W).ofLp (i, b', w')) = ket j := by
        ext i; simp [ket_apply]
      rw [harg, shiftUnitary_ket, ket_apply, ket_apply]
      simp [sub_eq_add_neg]
    · have harg : (WithLp.toLp 2 fun i : Fin n =>
          (ket (j, b, w) : ValueState (Fin n) (ZMod n) W).ofLp (i, b', w')) = 0 := by
        ext i
        have hne : (i, b', w') ≠ (j, b, w) := fun h =>
          hbw ⟨(Prod.mk.inj (Prod.mk.inj h).2).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
        simp [ket_apply, hne]
      have hne2 : (i', b', w') ≠ ((finZModEquiv n).symm (finZModEquiv n j - a), b, w) :=
        fun h => hbw ⟨(Prod.mk.inj (Prod.mk.inj h).2).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
      rw [harg, map_zero, ket_apply]
      simp [hne2]
  have hUa : Ua (ket ((finZModEquiv n).symm (finZModEquiv n j - a), b, w)) =
      ket (j, b, w) := by
    ext ⟨i', b', w'⟩
    simp only [Ua, fiberUnitary_apply, idxEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    by_cases hbw : b' = b ∧ w' = w
    · obtain ⟨rfl, rfl⟩ := hbw
      have harg : (WithLp.toLp 2 fun i : Fin n =>
          (ket ((finZModEquiv n).symm (finZModEquiv n j - a), b', w') :
            ValueState (Fin n) (ZMod n) W).ofLp (i, b', w')) =
          ket ((finZModEquiv n).symm (finZModEquiv n j - a)) := by
        ext i; simp [ket_apply]
      rw [harg, shiftUnitary_ket, ket_apply, ket_apply]
      simp
    · have harg : (WithLp.toLp 2 fun i : Fin n =>
          (ket ((finZModEquiv n).symm (finZModEquiv n j - a), b, w) :
            ValueState (Fin n) (ZMod n) W).ofLp (i, b', w')) = 0 := by
        ext i
        have hne : (i, b', w') ≠ ((finZModEquiv n).symm (finZModEquiv n j - a), b, w) :=
          fun h => hbw ⟨(Prod.mk.inj (Prod.mk.inj h).2).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
        simp [ket_apply, hne]
      have hne2 : (i', b', w') ≠ (j, b, w) := fun h =>
        hbw ⟨(Prod.mk.inj (Prod.mk.inj h).2).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
      rw [harg, map_zero, ket_apply]
      simp [hne2]
  change Ua (hatOracle x (Uma (ket (j, b, w)))) = _
  rw [hUma, hatOracle_ket, map_smul, hUa]

/-- Fourier basis state `|φ_k⟩ = n^{-1/2} ∑_j exp (i j k θ) |j⟩` (`R3.tex:419`). -/
noncomputable def fourierKet (n : ℕ) [NeZero n] (k : ZMod n) : EuclideanSpace ℂ (ZMod n) :=
  fourierTransform n (ket k)

theorem fourierTransform_symm_fourierKet (n : ℕ) [NeZero n] (k : ZMod n) :
    (fourierTransform n).symm (fourierKet n k) = ket k := by
  simp [fourierKet]

theorem fourierKet_apply (n : ℕ) [NeZero n] (k j : ZMod n) :
    (fourierKet n k).ofLp j =
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((j * k).val : ℂ) * (theta n : ℂ))
        := by
  simp only [fourierKet, fourierTransform, qftEquiv_apply, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_univ, ↓reduceIte, stdAddChar_eq_exp_theta]

/-- Orthonormality of the Fourier basis `{|φ_k⟩}` (`R3.tex:425`). -/
theorem inner_fourierKet (n : ℕ) [NeZero n] (k l : ZMod n) :
    @inner ℂ _ _ (fourierKet n k) (fourierKet n l) = if k = l then 1 else 0 := by
  rw [fourierKet, fourierKet, LinearIsometryEquiv.inner_map_map, ket, ket,
    EuclideanSpace.inner_single_left, PiLp.single_apply]
  simp

/-- Rank-one Fourier projection `P_j = |φ_j⟩⟨φ_j|` (`R3.tex:431`). -/
noncomputable def fourierProj (n : ℕ) [NeZero n] (j : ZMod n) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun r c => (fourierKet n j).ofLp r * star ((fourierKet n j).ofLp c)

theorem fourierProj_apply (n : ℕ) [NeZero n] (j r c : ZMod n) :
    fourierProj n j r c = (fourierKet n j).ofLp r * star ((fourierKet n j).ofLp c) := by
  unfold fourierProj; rfl

/-- The Fourier basis measurement `{P_j}` forms a POVM on `ZMod n` (`R3.tex:434`). -/
noncomputable def fourierPOVM (n : ℕ) [NeZero n] : POVM (ZMod n) (ZMod n) where
  effect := fourierProj n
  posSemidef j := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext r c
      simp [fourierProj, Matrix.conjTranspose_apply, mul_comm]
    · have hquad : star v ⬝ᵥ (fourierProj n j *ᵥ v) =
          (star v ⬝ᵥ (fourierKet n j).ofLp) * star (star v ⬝ᵥ (fourierKet n j).ofLp) := by
        simp only [fourierProj, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply,
          star_sum, star_mul', star_star]
        rw [Finset.sum_mul]
        refine sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun c _ => ?_
        ring
      rw [hquad, Complex.star_def, Complex.mul_conj']
      exact_mod_cast sq_nonneg ‖star v ⬝ᵥ (fourierKet n j).ofLp‖
  sum_effect := by
    ext r c
    simp only [Matrix.sum_apply, fourierProj, Matrix.of_apply, Matrix.one_apply]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hterm : ∀ j : ZMod n,
        (fourierKet n j).ofLp r * star ((fourierKet n j).ofLp c) =
          (n : ℂ)⁻¹ * ZMod.stdAddChar (j * (r - c)) := fun j => by
      simp only [fourierKet, fourierTransform, qftEquiv_apply, ket_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte, star_mul', Complex.star_def,
        Complex.conj_ofReal, ← AddChar.map_neg_eq_conj]
      calc
        _ = ((((Real.sqrt n)⁻¹ : ℝ) : ℂ) * (((Real.sqrt n)⁻¹ : ℝ) : ℂ)) *
              (ZMod.stdAddChar (r * j) * ZMod.stdAddChar (-(c * j))) := by ring
        _ = (n : ℂ)⁻¹ * ZMod.stdAddChar (j * (r - c)) := by
          rw [sqrt_inv_mul_sqrt_inv n, ← AddChar.map_add_eq_mul]
          congr 2; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card]
    by_cases hrc : r = c
    · subst hrc; simp [inv_mul_cancel₀ hnC]
    · have hne : r - c ≠ 0 := sub_ne_zero.mpr hrc
      simp [hrc, hne]

theorem fourierPOVM_effect (n : ℕ) [NeZero n] (j : ZMod n) :
    (fourierPOVM n).effect j = fourierProj n j := by
  unfold fourierPOVM; rfl

/-! ### Conjectures 1–4 (`R3.tex:286, 291, 571, 581`) -/

/-- **Conjecture 1** (`con:mod`, `R3.tex:286`, Cornelissen–Mande–Ozols–de Wolf 2021; proved in
`Mod.lean`): for `1 < m ≤ n`, `Q_E(MOD_m^n) = ⌈n (1 - 1 / m)⌉`. -/
@[expose]
def ConjectureMod : Prop :=
  ∀ (n m : ℕ) [NeZero m], 1 < m → m ≤ n →
    exactQuantumQueryComplexity (modFun n m) = Nat.ceil ((n : ℝ) * (1 - 1 / (m : ℝ)))

/-- **Conjecture 2** (`con:kl`, `R3.tex:291`, Ambainis–Iraids–Nagaj 2017; proved for `k = 0` and
`(k, l) = (1, n - 1)` in `ExactKL.lean`): if `l - k ≥ 2`, `Q_E(EXACT_{k,l}^n) =
  max (n - k) l - 1`. -/
@[expose]
def ConjectureExactKL : Prop :=
  ∀ (n k l : ℕ) [NeZero n], l ≤ n → k + 2 ≤ l →
    exactQuantumQueryComplexity (exactPairFun n k l) = max (n - k) l - 1

/-- **Conjecture 3** (`con1`, `R3.tex:571`): a total symmetric function `f : BitString n → X` is
evasive (`Q_E(f) = n`) iff `F(0)` is unique or `F(n)` is unique. -/
@[expose]
def ConjectureSymmetricEvasive.{u} : Prop :=
  ∀ (n : ℕ) [NeZero n] (X : Type u) [Fintype X] (f : BitString n → X), IsSymmetricFun f →
    (exactQuantumQueryComplexity f = n ↔
      (∀ i : ℕ, 1 ≤ i → i ≤ n → univariateOf f 0 ≠ univariateOf f i) ∨
      (∀ i : ℕ, i < n → univariateOf f n ≠ univariateOf f i))

/-- **Conjecture 4** (`con2`, `R3.tex:581`): if a total symmetric function `f : BitString n → X`
satisfies `F(0) = F(i)` and `F(j) = F(n)` for `1 ≤ i ≤ n`, `j < n` with `i + j ≠ n`, then
`Q_E(f) < n`. -/
@[expose]
def ConjectureSymmetricNonEvasive.{u} : Prop :=
  ∀ (n : ℕ) [NeZero n] (X : Type u) [Fintype X] (f : BitString n → X), IsSymmetricFun f →
    ∀ i j : ℕ, 1 ≤ i → i ≤ n → j < n → i + j ≠ n →
      univariateOf f 0 = univariateOf f i → univariateOf f j = univariateOf f n →
      exactQuantumQueryComplexity f < n

end Papers.arxiv_2303_10935
