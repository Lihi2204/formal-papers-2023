module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Fabian Taubert, "Nonlinear
   Approximation with Subsampled Rank-1 Lattices", arXiv:2303.17541v2,
   https://arxiv.org/abs/2303.17541v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_17541/README.md.
-/

public import Papers.arxiv_2303_17541.Rank1Lattice

/-!
# Counterexample for the Slice-$L^2$ vs. Global-$L^2$ Bound in Theorem III.2

Constructs an explicit bivariate trigonometric polynomial
$$f(x_0, x_1) = 1 - \frac{1}{400}\sum_{l = 1}^{400} e^{2\pi i (x_0 + l x_1)}$$
on $\mathbb{T}^2$ demonstrating why the global $L^2(\mathbb{T}^d)$ tail norm
`\|f - P_{I_\delta} f\|_{L^2(\mathbb{T}^d)}` in equation (290) of Theorem III.2
cannot bound the slice-$L^2(\mathbb{T}^t)$ tail norm
`\|f(\cdot, \bm\xi^i) - P_{I_{\{1,\dots,t\}}} f(\cdot, \bm\xi^i)\|_{L^2(\mathbb{T}^t)}` appearing
in line 743 of the proof.

## Main declarations

- `Papers.arxiv_2303_17541.errataWitnessFreq` and
  `Papers.arxiv_2303_17541.errataWitnessFun`: explicit bivariate trigonometric polynomial on
  `UnitAddTorus (Fin 2)` with `N = 400` sub-threshold modes `(1, l)`.
- `Papers.arxiv_2303_17541.errataWitness_global_l2Norm_lt_slice_l2Norm`: proves that at anchor
  `ξ = 0`, the slice-$L^2(\mathbb{T}^1)$ error equals `1` while the global $L^2(\mathbb{T}^2)$
  error equals `1 / 20`.
- `Papers.arxiv_2303_17541.errataWitness_rank1Lattice_reconstructing`: proves that the
  2-point rank-1 lattice `rank1LatticePoint 2 (fun _ ↦ 1)` is reconstructing on
  `I_1^M = {(0), (1)}` and satisfies `|I_1^M \ I_1| ≤ (9 / 2) |I_1|` for `I_1 = {(0)}`.
- `Papers.arxiv_2303_17541.errataWitness_projCylinder_eq`: proves that `projCylinder` onto
  `I_1^M × 𝕋^1` reproduces `errataWitnessFun` identically so `‖f - P_{I_1^M × 𝕋^1} f‖_∞ = 0`.
- `Papers.arxiv_2303_17541.errataWitness_approxProj_zero_lt_global_threshold`: proves that the
  least-squares approximated projected Fourier coefficient at `ξ = 0` on a 1-point subsample of
  `X^M` vanishes (`0`) even though the full global-error threshold
  `δ / √2 - 4 ‖f - P_{I_δ} f‖_{L^2} - 2 ‖f - P_{I_1^M × 𝕋^1} f‖_∞` is strictly positive.
- `Papers.arxiv_2303_17541.not_slice_l2Norm_le_global_l2Norm`: standard-Lean-axioms universal
  negation showing that even for continuous `f` with `projFreqSet ht I_δ ⊆ I_t` and
  `I_δ = {m | 1 / 2 ≤ ‖f̂_m‖}`, the slice-$L^2(\mathbb{T}^t)$ remainder at an anchor `ξ` need
  not be bounded by the global $L^2(\mathbb{T}^d)$ remainder.

## Source correspondence

- `paper_expand.tex` (`arXiv:2303.17541v2`): Theorem III.2
  (`\label{thm:dinc}`, eq. 290 vs. proof line 743).

## Formalization notes

- Formalizes the bivariate trigonometric polynomial demonstrating why the slice-$L^2(\mathbb{T}^t)$
  error at proof line 743 is not bounded pointwise by the global $L^2(\mathbb{T}^d)$ tail in
  equation (290). Theorem III.2 nevertheless holds unconditionally as stated via Fubini–Parseval
  and $L^2(\mathbb{T}^{d-t})$-Minkowski in `Papers/arxiv_2303_17541/SparseFourierDetection.lean`.
-/

public section

noncomputable section

open scoped ComplexConjugate BigOperators Matrix MatrixOrder ComplexOrder

open MeasureTheory Finset

namespace Papers.arxiv_2303_17541

section ErrataWitness

/-- Frequency vector `(1, l) ∈ ℤ^2` for `l : ℕ`. -/
def errataWitnessFreq (l : ℕ) : Fin 2 → ℤ :=
  ![1, (l : ℤ)]

/-- Explicit bivariate trigonometric polynomial
`f(x) = 1 - (1 / 400) ∑_{l ∈ Finset.Icc 1 400} mFourier (1, l) x` on `UnitAddTorus (Fin 2)`. -/
def errataWitnessFun (x : UnitAddTorus (Fin 2)) : ℂ :=
  1 - (1 / 400 : ℂ) * ∑ l ∈ Finset.Icc 1 400, UnitAddTorus.mFourier (errataWitnessFreq l) x

private lemma errataWitnessFreq_injective : Function.Injective errataWitnessFreq := by
  intro a b hab
  have h1 := congr_fun hab 1
  simp only [errataWitnessFreq, Matrix.cons_val_one] at h1
  exact Int.ofNat.inj h1

private lemma errataWitnessFreq_ne_zero (l : ℕ) : errataWitnessFreq l ≠ 0 := by
  intro h
  have h0 := congr_fun h 0
  simp [errataWitnessFreq] at h0

private lemma mFourier_eval_zero {d : ℕ} (k : Fin d → ℤ) :
    UnitAddTorus.mFourier k (0 : UnitAddTorus (Fin d)) = 1 := by
  simp [UnitAddTorus.mFourier]

private lemma errataWitnessFun_eq_trigPoly :
    errataWitnessFun = fun x ↦
      ∑ k ∈ insert (0 : Fin 2 → ℤ) ((Finset.Icc 1 400).image errataWitnessFreq),
        (if k = 0 then (1 : ℂ) else -(1 / 400 : ℂ)) * UnitAddTorus.mFourier k x := by
  ext x
  rw [Finset.sum_insert]
  · simp only [ite_true, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, mul_one]
    rw [Finset.sum_image
      (f := fun k ↦ (if k = 0 then (1 : ℂ) else -(1 / 400 : ℂ)) * UnitAddTorus.mFourier k x)
      (g := errataWitnessFreq) (fun a _ b _ hab ↦ errataWitnessFreq_injective hab)]
    simp only [errataWitnessFun, sub_eq_add_neg]
    refine congr_arg ((1 : ℂ) + ·) ?_
    have hterm : ∀ l ∈ Finset.Icc 1 400,
        -(1 / 400 : ℂ) * UnitAddTorus.mFourier (errataWitnessFreq l) x =
          (if errataWitnessFreq l = 0 then (1 : ℂ) else -(1 / 400 : ℂ)) *
            UnitAddTorus.mFourier (errataWitnessFreq l) x := by
      intro l _
      rw [ite_eq_right_of_eq_false _ _ (eq_false (errataWitnessFreq_ne_zero l))]
    rw [← neg_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  · simp only [Finset.mem_image, not_exists, not_and]
    intro l _ hl
    exact errataWitnessFreq_ne_zero l hl

private lemma errataWitness_mFourierCoeff_zero :
    UnitAddTorus.mFourierCoeff errataWitnessFun 0 = 1 := by
  rw [errataWitnessFun_eq_trigPoly, mFourierCoeff_trigPoly]
  simp

private lemma errataWitnessFun_sub_proj_zero :
    (fun x ↦ errataWitnessFun x - fourierProj ({0} : Finset (Fin 2 → ℤ)) errataWitnessFun x) =
      fun x ↦ ∑ k ∈ (Finset.Icc 1 400).image errataWitnessFreq,
        (-(1 / 400 : ℂ)) * UnitAddTorus.mFourier k x := by
  ext x
  simp only [fourierProj_apply, Finset.sum_singleton, errataWitness_mFourierCoeff_zero,
    UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, mul_one, errataWitnessFun]
  rw [Finset.sum_image (f := fun k ↦ (-(1 / 400 : ℂ)) * UnitAddTorus.mFourier k x)
    (g := errataWitnessFreq) (fun a _ b _ hab ↦ errataWitnessFreq_injective hab)]
  simp only [sub_eq_add_neg, add_neg_cancel_comm, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

private lemma errataWitness_slice0_eq :
    (fun x : UnitAddTorus (Fin 1) ↦ errataWitnessFun (splitTorus (by decide : 1 ≤ 2) x 0)) =
      fun x ↦ 1 - UnitAddTorus.mFourier (fun _ : Fin 1 ↦ (1 : ℤ)) x := by
  ext x
  simp only [errataWitnessFun]
  have hterm : ∀ l ∈ Finset.Icc 1 400,
      UnitAddTorus.mFourier (errataWitnessFreq l) (splitTorus (by decide : 1 ≤ 2) x 0) =
        UnitAddTorus.mFourier (fun _ : Fin 1 ↦ (1 : ℤ)) x := by
    intro l _
    have hfreq : errataWitnessFreq l =
        splitFreq (by decide : 1 ≤ 2) (fun _ : Fin 1 ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ (l : ℤ)) := by
      ext j
      rw [splitFreq_def]
      fin_cases j <;> simp [errataWitnessFreq]
    rw [hfreq, mFourier_splitFreq_splitTorus, mFourier_eval_zero, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
  norm_num
  ring

/-- The global $L^2(\mathbb{T}^2)$ projection error onto `I_δ = {(0, 0)}` for `δ = 1 / 2` is
`1 / 20`, whereas the slice-$L^2(\mathbb{T}^1)$ projection error at `ξ = 0` onto `{(0)}` is `1`. -/
theorem errataWitness_global_l2Norm_lt_slice_l2Norm :
    let ht : 1 ≤ 2 := by decide
    let I_δ : Finset (Fin 2 → ℤ) := {0}
    let I_1 : Finset (Fin 1 → ℤ) := {0}
    let slice0 : UnitAddTorus (Fin 1) → ℂ := fun x ↦ errataWitnessFun (splitTorus ht x 0)
    l2Norm (fun x ↦ errataWitnessFun x - fourierProj I_δ errataWitnessFun x) = 1 / 20 ∧
      l2Norm (fun x ↦ slice0 x - fourierProj I_1 slice0 x) = 1 ∧
      l2Norm (fun x ↦ errataWitnessFun x - fourierProj I_δ errataWitnessFun x) <
        l2Norm (fun x ↦ slice0 x - fourierProj I_1 slice0 x) := by
  dsimp only
  have hglobal_sq :
      l2NormSq (fun x ↦ errataWitnessFun x -
        fourierProj ({0} : Finset (Fin 2 → ℤ)) errataWitnessFun x) = (1 / 20 : ℝ) ^ 2 := by
    rw [errataWitnessFun_sub_proj_zero, l2NormSq_trigPoly,
      Finset.sum_image (g := errataWitnessFreq)
        (fun a _ b _ hab ↦ errataWitnessFreq_injective hab)]
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    norm_num
  have hglobal :
      l2Norm (fun x ↦ errataWitnessFun x -
        fourierProj ({0} : Finset (Fin 2 → ℤ)) errataWitnessFun x) = 1 / 20 := by
    rw [l2Norm_def, hglobal_sq, Real.sqrt_sq (by norm_num)]
  have hslice_sub :
      (fun x : UnitAddTorus (Fin 1) ↦
        errataWitnessFun (splitTorus (by decide : 1 ≤ 2) x 0) -
          fourierProj ({0} : Finset (Fin 1 → ℤ))
            (fun y ↦ errataWitnessFun (splitTorus (by decide : 1 ≤ 2) y 0)) x) =
        fun x ↦ ∑ k ∈ ({fun _ : Fin 1 ↦ (1 : ℤ)} : Finset (Fin 1 → ℤ)),
          (-1 : ℂ) * UnitAddTorus.mFourier k x := by
    have hne : (0 : Fin 1 → ℤ) ≠ fun _ : Fin 1 ↦ (1 : ℤ) := by
      intro h; have h0 := congr_fun h 0; simp at h0
    have hrew : (fun x : UnitAddTorus (Fin 1) ↦
        1 - UnitAddTorus.mFourier (fun _ : Fin 1 ↦ (1 : ℤ)) x) =
        fun x ↦ ∑ k ∈ ({0, fun _ : Fin 1 ↦ (1 : ℤ)} : Finset (Fin 1 → ℤ)),
          (if k = 0 then (1 : ℂ) else -1) * UnitAddTorus.mFourier k x := by
      ext x
      rw [Finset.sum_pair hne]
      simp [hne.symm, sub_eq_add_neg, UnitAddTorus.mFourier_zero]
    have hcoeff0 :
        UnitAddTorus.mFourierCoeff
          (fun y : UnitAddTorus (Fin 1) ↦
            errataWitnessFun (splitTorus (by decide : 1 ≤ 2) y 0)) 0 = 1 := by
      rw [errataWitness_slice0_eq, hrew, mFourierCoeff_trigPoly]
      have hmem0 : (0 : Fin 1 → ℤ) ∈ ({0, fun _ : Fin 1 ↦ (1 : ℤ)} : Finset (Fin 1 → ℤ)) := by
        simp
      rw [ite_eq_left_of_eq_true _ _ (eq_true hmem0)]
      simp
    ext x
    simp only [fourierProj_apply, Finset.sum_singleton, hcoeff0, UnitAddTorus.mFourier_zero,
      ContinuousMap.one_apply, mul_one]
    rw [congr_fun errataWitness_slice0_eq x]
    ring
  have hslice_sq :
      l2NormSq (fun x : UnitAddTorus (Fin 1) ↦
        errataWitnessFun (splitTorus (by decide : 1 ≤ 2) x 0) -
          fourierProj ({0} : Finset (Fin 1 → ℤ))
            (fun y ↦ errataWitnessFun (splitTorus (by decide : 1 ≤ 2) y 0)) x) = 1 := by
    rw [hslice_sub, l2NormSq_trigPoly]
    norm_num
  have hslice :
      l2Norm (fun x : UnitAddTorus (Fin 1) ↦
        errataWitnessFun (splitTorus (by decide : 1 ≤ 2) x 0) -
          fourierProj ({0} : Finset (Fin 1 → ℤ))
            (fun y ↦ errataWitnessFun (splitTorus (by decide : 1 ≤ 2) y 0)) x) = 1 := by
    rw [l2Norm_def, hslice_sq, Real.sqrt_one]
  refine ⟨hglobal, hslice, ?_⟩
  rw [hglobal, hslice]
  norm_num

/-- The 2-point rank-1 lattice `rank1LatticePoint 2 (fun _ ↦ 1)` is reconstructing on
`I_1^M = {(0), (1)}` and satisfies `|I_1^M \ I_1| ≤ (9 / 2) |I_1|` for `I_1 = {(0)}`. -/
theorem errataWitness_rank1Lattice_reconstructing :
    IsReconstructingOn (rank1LatticePoint 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
      ({0, fun _ : Fin 1 ↦ (1 : ℤ)} : Finset (Fin 1 → ℤ)) ∧
      ((({0, fun _ : Fin 1 ↦ (1 : ℤ)} : Finset (Fin 1 → ℤ)) \ {0}).card : ℝ) ≤
        (9 / 2 : ℝ) * (({0} : Finset (Fin 1 → ℤ)).card : ℝ) := by
  classical
  let e₁ : Fin 1 → ℤ := fun _ ↦ 1
  refine ⟨?_, ?_⟩
  · have hlat : (fun _ : Fin 1 ↦ (1 : ℝ)) = fun j ↦ (e₁ j : ℝ) := by ext j; simp [e₁]
    rw [hlat, isReconstructingOn_rank1LatticePoint_iff (by decide : 0 < 2) e₁]
    intro m hm hdvd
    rcases mem_diffSet_iff.mp hm with ⟨k, hk, l, hl, rfl⟩
    have hk' : k = 0 ∨ k = e₁ := by simpa using hk
    have hl' : l = 0 ∨ l = e₁ := by simpa using hl
    rcases hk' with rfl | rfl <;> rcases hl' with rfl | rfl
    · simp
    · simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, e₁, mul_one, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_ofNat] at hdvd
      omega
    · simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, e₁, mul_one, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_ofNat] at hdvd
      omega
    · simp
  · have hne : (0 : Fin 1 → ℤ) ≠ e₁ := fun h ↦ by simpa [e₁] using congr_fun h 0
    have hsdiff : ({0, e₁} : Finset (Fin 1 → ℤ)) \ {0} = {e₁} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · exact False.elim (hx rfl)
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hne.symm⟩
    rw [hsdiff, Finset.card_singleton, Finset.card_singleton]
    norm_num

/-- The cylinder Fourier projection onto `I_1^M × 𝕋^1` with `I_1^M = {(0), (1)}` reproduces
`errataWitnessFun` identically, so `‖f - P_{I_1^M × 𝕋^1} f‖_∞ = 0`. -/
theorem errataWitness_projCylinder_eq :
    (∀ y, projCylinder (by decide : 1 ≤ 2)
      ({0, fun _ : Fin 1 ↦ (1 : ℤ)} : Finset (Fin 1 → ℤ)) errataWitnessFun y =
      errataWitnessFun y) ∧
      supNorm (fun y ↦ errataWitnessFun y -
        projCylinder (by decide : 1 ≤ 2)
          ({0, fun _ : Fin 1 ↦ (1 : ℤ)} : Finset (Fin 1 → ℤ)) errataWitnessFun y) = 0 := by
  classical
  let ht : 1 ≤ 2 := by decide
  let e₁ : Fin 1 → ℤ := fun _ ↦ 1
  let I_1_M : Finset (Fin 1 → ℤ) := {0, e₁}
  have hne : (0 : Fin 1 → ℤ) ≠ e₁ := fun h ↦ by simpa [e₁] using congr_fun h 0
  let c₁ : UnitAddTorus (Fin (2 - 1)) → ℂ := fun ξ ↦
    -(1 / 400 : ℂ) * ∑ l ∈ Finset.Icc 1 400, UnitAddTorus.mFourier (fun _ : Fin 1 ↦ Int.ofNat l) ξ
  have hslice : ∀ (ξ : UnitAddTorus (Fin (2 - 1))) (x : UnitAddTorus (Fin 1)),
      errataWitnessFun (splitTorus ht x ξ) =
        ∑ k ∈ I_1_M, (if k = 0 then (1 : ℂ) else c₁ ξ) * UnitAddTorus.mFourier k x := by
    intro ξ x
    rw [Finset.sum_pair hne]
    simp only [ite_true, ite_eq_right_of_eq_false _ _ (eq_false hne.symm),
      UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, mul_one, errataWitnessFun]
    have hterm : ∀ l ∈ Finset.Icc 1 400,
        UnitAddTorus.mFourier (errataWitnessFreq l) (splitTorus ht x ξ) =
          UnitAddTorus.mFourier e₁ x * UnitAddTorus.mFourier (fun _ : Fin 1 ↦ Int.ofNat l) ξ := by
      intro l _
      have hfreq : errataWitnessFreq l = splitFreq ht e₁ (fun _ : Fin 1 ↦ Int.ofNat l) := by
        ext j; rw [splitFreq_def]; fin_cases j <;> simp [errataWitnessFreq, e₁]
      rw [hfreq, mFourier_splitFreq_splitTorus]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    simp only [c₁]
    ring
  have hproj_eq : ∀ y : UnitAddTorus (Fin 2),
      projCylinder ht I_1_M errataWitnessFun y = errataWitnessFun y := by
    intro y
    let x₀ : UnitAddTorus (Fin 1) := fun j ↦ y ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩
    let ξ₀ : UnitAddTorus (Fin (2 - 1)) := fun j ↦ y ⟨1 + j.1, by omega⟩
    have hy : splitTorus ht x₀ ξ₀ = y := by
      ext j; rw [splitTorus_def]; fin_cases j <;> simp [x₀, ξ₀]
    rw [projCylinder_def]
    change fourierProj I_1_M (fun x ↦ errataWitnessFun (splitTorus ht x ξ₀)) x₀ =
      errataWitnessFun y
    have hfun : (fun x ↦ errataWitnessFun (splitTorus ht x ξ₀)) =
        fun x ↦ ∑ k ∈ I_1_M, (if k = 0 then (1 : ℂ) else c₁ ξ₀) * UnitAddTorus.mFourier k x :=
      funext (hslice ξ₀)
    simp only [fourierProj_apply]
    have hcoeff : ∀ k ∈ I_1_M,
        UnitAddTorus.mFourierCoeff (fun x ↦ errataWitnessFun (splitTorus ht x ξ₀)) k =
          if k = 0 then (1 : ℂ) else c₁ ξ₀ := by
      intro k hk
      rw [hfun, mFourierCoeff_trigPoly, ite_eq_left_of_eq_true _ _ (eq_true hk)]
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff k hk], ← hslice ξ₀ x₀, hy]
  refine ⟨hproj_eq, ?_⟩
  have hzero : (fun y ↦ errataWitnessFun y - projCylinder ht I_1_M errataWitnessFun y) =
      fun _ ↦ (0 : ℂ) := by
    ext y; rw [hproj_eq y, sub_self]
  rw [hzero, supNorm_def]
  simp

/-- At `ξ = 0`, the approximated projected Fourier coefficient `approxProjFourierCoeff` on
`I_1 = {(0)}` using the 1-point subsample `X = (X^M 0) ∈ (𝕋^1)^1` of `X^M` equals `0`, strictly
below the full positive global-error threshold
`(1 / 2) / √2 - 4 * (1 / 20) - 2 * 0 > 0` from equation (290). -/
theorem errataWitness_approxProj_zero_lt_global_threshold :
    let ht : 1 ≤ 2 := by decide
    let I_δ : Finset (Fin 2 → ℤ) := {0}
    let I_1 : Finset (Fin 1 → ℤ) := {0}
    let I_1_M : Finset (Fin 1 → ℤ) := {0, fun _ ↦ 1}
    let X : Fin 1 → UnitAddTorus (Fin 1) := fun _ ↦ rank1LatticePoint 2 (fun _ ↦ 1) 0
    approxProjFourierCoeff ht I_1 X errataWitnessFun 0 0 = 0 ∧
      0 < (1 / 2 : ℝ) / Real.sqrt 2 -
        4 * l2Norm (fun x ↦ errataWitnessFun x - fourierProj I_δ errataWitnessFun x) -
        2 * supNorm (fun y ↦ errataWitnessFun y - projCylinder ht I_1_M errataWitnessFun y) := by
  dsimp only
  have hX0 : (fun _ : Fin 1 ↦ rank1LatticePoint 2 (fun _ : Fin 1 ↦ (1 : ℝ)) 0) =
      fun _ ↦ (0 : UnitAddTorus (Fin 1)) := by
    ext _ j
    simp [rank1LatticePoint_def]
  have hval0 : errataWitnessFun (splitTorus (by decide : 1 ≤ 2) 0 0) = 0 := by
    have hsplit0 : splitTorus (by decide : 1 ≤ 2) (0 : UnitAddTorus (Fin 1))
        (0 : UnitAddTorus (Fin 1)) = 0 := by
      ext j
      rw [splitTorus_def]
      dsimp only
      split_ifs <;> rfl
    rw [hsplit0]
    simp only [errataWitnessFun, mFourier_eval_zero, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    norm_num
  have happrox0 :
      approxProjFourierCoeff (by decide : 1 ≤ 2) ({0} : Finset (Fin 1 → ℤ))
        (fun _ : Fin 1 ↦ rank1LatticePoint 2 (fun _ : Fin 1 ↦ (1 : ℝ)) 0)
        errataWitnessFun 0 0 = 0 := by
    rw [hX0, approxProjFourierCoeff_def]
    have hlsq0 : lsqTrigApprox ({0} : Finset (Fin 1 → ℤ))
        (fun _ : Fin 1 ↦ (0 : UnitAddTorus (Fin 1)))
        (fun x ↦ errataWitnessFun (splitTorus (by decide : 1 ≤ 2) x 0)) = 0 := by
      ext x
      simp only [lsqTrigApprox_apply, ContinuousMap.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hc0 : lsqFourierCoeff ({0} : Finset (Fin 1 → ℤ))
          (fun _ : Fin 1 ↦ (0 : UnitAddTorus (Fin 1)))
          (fun y ↦ errataWitnessFun (splitTorus (by decide : 1 ≤ 2) y 0)) k = 0 := by
        rw [lsqFourierCoeff_def]
        have hy0 : (fun r : Fin 1 ↦ errataWitnessFun (splitTorus (by decide : 1 ≤ 2) 0 0)) = 0 := by
          ext r; exact hval0
        rw [hy0, Matrix.mulVec_zero, Matrix.mulVec_zero, Pi.zero_apply]
      rw [hc0, zero_mul]
    rw [hlsq0]
    simp [UnitAddTorus.mFourierCoeff]
  refine ⟨happrox0, ?_⟩
  rw [errataWitness_global_l2Norm_lt_slice_l2Norm.1, errataWitness_projCylinder_eq.2]
  have hsq : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv : (1 / 4 : ℝ) < (1 / 2 : ℝ) / Real.sqrt 2 := by
    rw [lt_div_iff₀ hpos]
    linarith
  linarith

/-- Continuity of `errataWitnessFun` as a finite trigonometric polynomial. -/
lemma errataWitnessFun_continuous : Continuous errataWitnessFun := by
  unfold errataWitnessFun
  exact continuous_const.sub (continuous_const.mul
    (continuous_finsetSum _ fun l _ ↦ (UnitAddTorus.mFourier (errataWitnessFreq l)).continuous))

/-- Characterization of the threshold frequency set `I_δ = {0}` for `errataWitnessFun` at
`δ = 1 / 2`: only the zero frequency has Fourier coefficient norm `≥ 1 / 2`. -/
lemma errataWitness_I_delta_iff :
    ∀ m, m ∈ ({0} : Finset (Fin 2 → ℤ)) ↔
      (1 / 2 : ℝ) ≤ ‖UnitAddTorus.mFourierCoeff errataWitnessFun m‖ := by
  intro m
  rw [errataWitnessFun_eq_trigPoly, mFourierCoeff_trigPoly]
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Finset.mem_singleton, Finset.mem_insert, true_or, ite_true, norm_one, true_iff]
    norm_num
  · simp only [Finset.mem_singleton, hm0, false_iff, not_le, Finset.mem_insert, false_or,
      ite_false]
    split_ifs <;> norm_num

private lemma errataWitnessFun_summable :
    Summable (fun m ↦ UnitAddTorus.mFourierCoeff errataWitnessFun m) := by
  rw [errataWitnessFun_eq_trigPoly]
  refine summable_of_ne_finset_zero
    (s := insert (0 : Fin 2 → ℤ) ((Finset.Icc 1 400).image errataWitnessFreq)) fun m hm ↦ ?_
  rw [mFourierCoeff_trigPoly, ite_eq_right_of_eq_false _ _ (eq_false hm)]

/-- Universal negation of the pointwise slice-$L^2(\mathbb{T}^t)$ vs. global-$L^2(\mathbb{T}^d)$
truncation bound implicitly assumed in line 743 of Theorem III.2's proof: even for continuous
trigonometric polynomials `f` with `1 ≤ t < d`, `I_δ.Nonempty`, `projFreqSet ht I_δ ⊆ I_t`, and
`I_δ = {m | 1 / 2 ≤ ‖f̂_m‖}`, the slice-$L^2$ remainder at an anchor `ξ` can strictly exceed
the global-$L^2$ remainder. -/
theorem not_slice_l2Norm_le_global_l2Norm :
    ¬ ∀ (d t : ℕ) (ht : t ≤ d) (f : UnitAddTorus (Fin d) → ℂ)
      (I_δ : Finset (Fin d → ℤ)) (I_t : Finset (Fin t → ℤ))
      (ξ : UnitAddTorus (Fin (d - t))),
      1 ≤ t →
      t < d →
      Continuous f →
      Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m) →
      I_δ.Nonempty →
      (∀ m, m ∈ I_δ ↔ (1 / 2 : ℝ) ≤ ‖UnitAddTorus.mFourierCoeff f m‖) →
      projFreqSet ht I_δ ⊆ I_t →
      l2Norm (fun x ↦ f (splitTorus ht x ξ) -
        fourierProj I_t (fun x' ↦ f (splitTorus ht x' ξ)) x) ≤
      l2Norm (fun x ↦ f x - fourierProj I_δ f x) := by
  intro h
  have hsub : projFreqSet (by decide : 1 ≤ 2) ({0} : Finset (Fin 2 → ℤ)) ⊆ {0} := by
    intro k hk
    rcases (mem_projFreqSet_iff (by decide : 1 ≤ 2)).mp hk with ⟨m, hm, rfl⟩
    rw [Finset.mem_singleton] at hm ⊢
    subst hm
    ext j
    rfl
  have hle := h 2 1 (by decide) errataWitnessFun {0} {0} 0 (by decide) (by decide)
    errataWitnessFun_continuous errataWitnessFun_summable ⟨0, by simp⟩
    errataWitness_I_delta_iff hsub
  exact not_le_of_gt errataWitness_global_l2Norm_lt_slice_l2Norm.2.2 hle

end ErrataWitness

end Papers.arxiv_2303_17541
