module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. A. Veliev, "On the differential
   operators of odd order with PT-symmetric periodic matrix coefficients", arXiv:2303.08703,
   https://arxiv.org/abs/2303.08703. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08703.PTSymmetry
public import Papers.arxiv_2303_08703.SpectralCurves
public import Papers.arxiv_2303_08703.WholeLineSpectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Spectral Symmetry, Odd-Order Real Spectrum, and PT-Symmetric Witness

Formalizes the main spectral theorems and intended-domain non-vacuity witness under standard Lean
axioms:

1. **Conjugate symmetry and symmetric curve decomposition of `σ(T) \ ℝ`**: for PT-symmetric
   continuous `1`-periodic coefficients, `star lam ∈ (diffOp P hP_cont hP.periodic).spectrum` if
   and only if `lam ∈ (diffOp P hP_cont hP.periodic).spectrum`, and the nonreal spectrum equals a
   union of conjugate-symmetric pairs `γ '' [0, 1] ∪ (star ∘ γ) '' [0, 1]` of continuous
   quasimomentum-parametrized Floquet dispersion curves.
2. **Real spectrum inclusion for odd order and odd matrix dimension**: when `Odd n` and `Odd m`,
   every real `r : ℝ` belongs to `(diffOp P hP_cont hP.periodic).spectrum`, proved via the
   Bloch-multiplier contradiction `S(r) = S_+(r) ⊕ S_-(r)`, `dim S_+(r) = dim S_-(r)`, and
   `n * m = 2 * dim S_+(r)`.
3. **Hilbert-space `S_±(λ)` equivalences**: linear isomorphisms between the classical half-line
   solution spaces `solPlusSubmodule`/`solMinusSubmodule` and their `L²` Hilbert subspaces
   `solPlusLpSubmodule`/`solMinusLpSubmodule`, commuting with PT-conjugate reflection.
4. **Intended-domain non-vacuity witness**: an explicit non-constant, non-diagonal `1`-periodic
   PT-symmetric `3 × 3` matrix coefficient family (`n = 3, m = 3`) whose whole-line spectrum
   contains all of `ℝ`.

## Main declarations

* `Papers.«arxiv-2303.08703».diffOp_spectrum_conj_iff`,
  `Papers.«arxiv-2303.08703».nonreal_diffOp_spectrum_eq_iUnion_symmetric_curves`:
  conjugate symmetry and symmetric continuous Floquet dispersion curve-pair decomposition of the
  nonreal whole-line spectrum.
* `Papers.«arxiv-2303.08703».real_mem_diffOp_spectrum`,
  `Papers.«arxiv-2303.08703».real_subset_diffOp_spectrum`: inclusion of `ℝ` inside the whole-line
  spectrum when `Odd n` and `Odd m`.
* `Papers.«arxiv-2303.08703».solPlusToLpEquiv`, `Papers.«arxiv-2303.08703».solMinusToLpEquiv`:
  linear isomorphisms between classical and `L²` half-line solution spaces.
* `Papers.«arxiv-2303.08703».examplePTMatrixCoeffs`,
  `Papers.«arxiv-2303.08703».examplePTMatrixCoeffs_witness`: concrete non-constant, non-diagonal
  `n = 3, m = 3` PT-symmetric periodic operator witness.

## Source correspondence

* `main.tex` (`arXiv:2303.08703`, lines 161–219 & 290–324):
  * `Theorem 1(b)` isomorphism `S_±(λ)` to `L²`: `Papers.«arxiv-2303.08703».solPlusToLpEquiv`,
    `Papers.«arxiv-2303.08703».solMinusToLpEquiv`.
  * `Theorem 2(a)`: `Papers.«arxiv-2303.08703».diffOp_spectrum_conj_iff`,
    `Papers.«arxiv-2303.08703».nonreal_diffOp_spectrum_eq_iUnion_symmetric_curves`.
  * `Theorem 2(b)`: `Papers.«arxiv-2303.08703».real_mem_diffOp_spectrum`,
    `Papers.«arxiv-2303.08703».real_subset_diffOp_spectrum`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_08703

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ### 1. Conjugate Symmetry and Symmetric Curve Decomposition of `σ(T) \ ℝ` -/

section NonrealSpectralCurves

/-- For continuous PT-symmetric periodic coefficients `P` (`0 < n`), the whole-line spectrum of
`diffOp` is invariant under complex conjugation: `star lam ∈ σ(T) ↔ lam ∈ σ(T)`. -/
theorem diffOp_spectrum_conj_iff {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP : IsPTSymmetric P) (lam : ℂ) :
    star lam ∈ (diffOp P hP_cont hP.periodic).spectrum ↔
      lam ∈ (diffOp P hP_cont hP.periodic).spectrum := by
  have hfwd : ∀ μ : ℂ, μ ∈ (diffOp P hP_cont hP.periodic).spectrum →
      star μ ∈ (diffOp P hP_cont hP.periodic).spectrum := fun μ hμ ↦ by
    rw [mem_diffOp_spectrum_iff_exists_quasiperiodic_sol P hn hP_cont hP.periodic μ] at hμ
    obtain ⟨Ψ, hΨ_mem, hΨ_ne, t, p, hp_per, hΨ_eq⟩ := hμ
    rw [mem_diffOp_spectrum_iff_exists_quasiperiodic_sol P hn hP_cont hP.periodic (star μ)]
    have hΦ_mem : ptReflect Ψ ∈ solSubmodule P (star μ) :=
      mem_solSubmodule_iff.mpr (isODESolution_ptReflect hP (mem_solSubmodule_iff.mp hΨ_mem))
    have hΦ_ne : ptReflect Ψ ≠ 0 := fun h0 ↦ hΨ_ne <| by
      simpa only [ptReflect_ptReflect, ptReflect_zero] using congrArg ptReflect h0
    let q : ℝ → Vec m := fun x ↦ vecConj m (p (-x))
    have hq_per : Function.Periodic q 1 := fun x ↦ by
      dsimp only [q]
      rw [neg_add, ← sub_eq_add_neg, hp_per.sub_eq]
    refine ⟨ptReflect Ψ, hΦ_mem, hΦ_ne, t, q, hq_per, fun x ↦ ?_⟩
    rw [ptReflect_apply, hΨ_eq (-x), map_smulₛₗ]
    have hconj_exp : (starRingEnd ℂ) (Complex.exp (Complex.I * (t : ℂ) * (-x : ℝ))) =
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; simp
    rw [hconj_exp]
  exact ⟨fun h ↦ by simpa only [star_star] using hfwd (star lam) h, hfwd lam⟩

/-- For continuous PT-symmetric periodic coefficients `P` (`0 < n`), the nonreal part of
`(diffOp P hP_cont hP.periodic).spectrum` equals the union of conjugate-symmetric pairs
`γ '' [0, 1] ∪ (star ∘ γ) '' [0, 1]` of continuous Floquet dispersion curves parametrized over
nondegenerate quasimomentum intervals `[a, b]` (`a < b`). -/
theorem nonreal_diffOp_spectrum_eq_iUnion_symmetric_curves {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP : IsPTSymmetric P) :
    (diffOp P hP_cont hP.periodic).spectrum \ Set.range Complex.ofReal =
      ⋃ (γ : ℝ → ℂ)
        (_ : ∃ a b : ℝ, a < b ∧ ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            γ s ∈ (quasiperiodicDiffOp P hP_cont (((1 - s) * a + s * b : ℝ) : ℂ)).spectrum ∧
              (γ s).im ≠ 0),
        (γ '' Set.Icc (0 : ℝ) 1 ∪ (star ∘ γ) '' Set.Icc (0 : ℝ) 1) := by
  have hmem_range_iff : ∀ z : ℂ, z ∉ Set.range Complex.ofReal ↔ z.im ≠ 0 := fun z ↦ by
    rw [Set.mem_range, not_exists]
    refine ⟨fun h him ↦ h z.re (Complex.ext rfl (by simp [him])), fun him x hx ↦ ?_⟩
    rw [← hx, Complex.ofReal_im] at him
    exact him rfl
  ext z
  simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_union, Set.mem_image, exists_prop,
    Function.comp_apply]
  constructor
  · rintro ⟨hz_spec, hz_nonreal⟩
    have hzim : z.im ≠ 0 := (hmem_range_iff z).mp hz_nonreal
    rw [diffOp_spectrum_eq_iUnion_Ico P hn hP_cont hP.periodic] at hz_spec
    simp only [Set.mem_iUnion, exists_prop] at hz_spec
    obtain ⟨t₀, _, ht₀⟩ := hz_spec
    obtain ⟨δ, γ, hδ, hcont, hhalf, hcurve⟩ :=
      exists_continuousOn_Icc_nonreal_spectral_curve P hn hP_cont hP.periodic t₀ ht₀ hzim
    refine ⟨γ, ⟨t₀ - δ, t₀ + δ, by linarith, hcont, hcurve⟩, Or.inl ⟨1 / 2, ?_, hhalf⟩⟩
    norm_num
  · rintro ⟨γ, ⟨a, b, _, _, hcurve⟩, (⟨s, hs, rfl⟩ | ⟨s, hs, hconj⟩)⟩
    · refine ⟨?_, (hmem_range_iff (γ s)).mpr (hcurve s hs).2⟩
      rw [diffOp_spectrum_eq_iUnion_real P hn hP_cont hP.periodic, Set.mem_iUnion]
      exact ⟨(1 - s) * a + s * b, (hcurve s hs).1⟩
    · have hstar_spec : γ s ∈ (diffOp P hP_cont hP.periodic).spectrum := by
        rw [diffOp_spectrum_eq_iUnion_real P hn hP_cont hP.periodic, Set.mem_iUnion]
        exact ⟨(1 - s) * a + s * b, (hcurve s hs).1⟩
      rw [← hconj]
      refine ⟨(diffOp_spectrum_conj_iff P hn hP_cont hP (γ s)).mpr hstar_spec,
        (hmem_range_iff (star (γ s))).mpr ?_⟩
      simpa only [Complex.star_def, Complex.conj_im, neg_ne_zero] using (hcurve s hs).2

end NonrealSpectralCurves

/-! ### 2. Odd-Order Odd-Rank Real Spectrum Inclusion -/

section OddOrderRealSpectrum

private lemma finrank_solPlusSubmodule_add_finrank_solMinusSubmodule_eq {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (hP_per : ∀ k, Function.Periodic (P k) 1) {lam : ℂ}
    (hmult : ∀ μ ∈ floquetMultipliers P lam, ‖μ‖ ≠ 1) :
    Module.finrank ℂ (solPlusSubmodule P lam) + Module.finrank ℂ (solMinusSubmodule P lam) =
      Module.finrank ℂ (solSubmodule P lam) := by
  let S := solSubmodule P lam
  have : FiniteDimensional ℂ S := finiteDimensional_solSubmodule P hn hP_cont lam
  let Sp : Submodule ℂ S := (solPlusSubmodule P lam).comap S.subtype
  let Sm : Submodule ℂ S := (solMinusSubmodule P lam).comap S.subtype
  have hfin_p : Module.finrank ℂ Sp = Module.finrank ℂ (solPlusSubmodule P lam) := by
    refine LinearEquiv.finrank_eq
      { toFun y := ⟨y.1.1, y.2⟩
        invFun y := ⟨⟨y.1, solPlusSubmodule_le_solSubmodule P lam y.2⟩, y.2⟩
        left_inv y := by ext; rfl
        right_inv y := by ext; rfl
        map_add' _ _ := by ext; rfl
        map_smul' _ _ := by ext; rfl }
  have hfin_m : Module.finrank ℂ Sm = Module.finrank ℂ (solMinusSubmodule P lam) := by
    refine LinearEquiv.finrank_eq
      { toFun y := ⟨y.1.1, y.2⟩
        invFun y := ⟨⟨y.1, solMinusSubmodule_le_solSubmodule P lam y.2⟩, y.2⟩
        left_inv y := by ext; rfl
        right_inv y := by ext; rfl
        map_add' _ _ := by ext; rfl
        map_smul' _ _ := by ext; rfl }
  have hsup : Sp ⊔ Sm = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨yp, ym, hyp_sol, hym_sol, hyp_lp, hym_lp, hy_eq⟩ :=
      exists_add_memLp_Ioi_Iio_of_norm_ne_one hn hP_cont hP_per hmult y.2
    let ypS : S := ⟨yp, hyp_sol⟩
    let ymS : S := ⟨ym, hym_sol⟩
    have hy_sum : y = ypS + ymS := Subtype.ext hy_eq
    have hyp_mem : ypS ∈ Sp := (mem_solPlusSubmodule_iff (P := P) (lam := lam)).mpr
      ⟨mem_solSubmodule_iff.mp hyp_sol, hyp_lp⟩
    have hym_mem : ymS ∈ Sm := (mem_solMinusSubmodule_iff (P := P) (lam := lam)).mpr
      ⟨mem_solSubmodule_iff.mp hym_sol, hym_lp⟩
    rw [hy_sum]
    exact Submodule.add_mem_sup hyp_mem hym_mem
  have hinf : Sp ⊓ Sm = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hyp, hym⟩
    have hyp' := (mem_solPlusSubmodule_iff (P := P) (lam := lam)).mp hyp
    have hym' := (mem_solMinusSubmodule_iff (P := P) (lam := lam)).mp hym
    rw [Submodule.mem_bot]
    exact Subtype.ext (eq_zero_of_isODESolution_memLp_Ioi_and_Iio hn hP_cont hP_per hmult
      (mem_solSubmodule_iff.mp y.2) hyp'.2 hym'.2)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq Sp Sm
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero, hfin_p, hfin_m] at hdim
  exact hdim.symm

/-- When both the differential order `n` and matrix size `m` are odd, every real number
`(r : ℂ)` (`r : ℝ`) belongs to `(diffOp P hP_cont hP.periodic).spectrum` for continuous
PT-symmetric `1`-periodic coefficients `P`. -/
theorem real_mem_diffOp_spectrum {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k))
    (hP : IsPTSymmetric P) (hn : Odd n) (hm : Odd m) (r : ℝ) :
    (r : ℂ) ∈ (diffOp P hP_cont hP.periodic).spectrum := by
  by_contra hr_not
  have hn_pos : 0 < n := hn.pos
  have hmult : ∀ μ ∈ floquetMultipliers P (r : ℂ), ‖μ‖ ≠ 1 := fun μ hμ hnorm ↦
    hr_not ((mem_diffOp_spectrum_iff_exists_norm_eq_one P hn_pos hP_cont hP.periodic (r : ℂ)).mpr
      ⟨μ, hμ, hnorm⟩)
  have hsum := finrank_solPlusSubmodule_add_finrank_solMinusSubmodule_eq hn_pos hP_cont hP.periodic
    hmult
  rw [finrank_solSubmodule P hn_pos hP_cont (r : ℂ),
    ← finrank_solPlusSubmodule_eq_finrank_solMinusSubmodule hP r, ← two_mul] at hsum
  exact Nat.not_even_iff_odd.mpr (hn.mul hm) ⟨Module.finrank ℂ (solPlusSubmodule P (r : ℂ)),
    by omega⟩

/-- When both the differential order `n` and matrix size `m` are odd, the entire real line lies in
`(diffOp P hP_cont hP.periodic).spectrum` for continuous PT-symmetric `1`-periodic `P`. -/
theorem real_subset_diffOp_spectrum {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k))
    (hP : IsPTSymmetric P) (hn : Odd n) (hm : Odd m) :
    Set.range Complex.ofReal ⊆ (diffOp P hP_cont hP.periodic).spectrum := by
  rintro _ ⟨r, rfl⟩
  exact real_mem_diffOp_spectrum P hP_cont hP hn hm r

end OddOrderRealSpectrum

/-! ### 3. Linear Isomorphisms Between Classical and `L²` Half-Line Solution Spaces -/

section HalfLineEquiv

/-- Linear equivalence from `solPlusSubmodule P lam` onto its `L²(0, ∞; ℂᵐ)` image
`solPlusLpSubmodule P lam` (`0 < n`, continuous `P`). -/
def solPlusToLpEquiv {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (lam : ℂ) : solPlusSubmodule P lam ≃ₗ[ℂ] solPlusLpSubmodule P lam :=
  LinearEquiv.ofBijective
    { toFun y := ⟨solPlusToLp P lam y, by
        rw [solPlusLpSubmodule_eq_range_solPlusToLp]
        exact LinearMap.mem_range.mpr ⟨y, rfl⟩⟩
      map_add' y₁ y₂ := Subtype.ext (map_add (solPlusToLp P lam) y₁ y₂)
      map_smul' c y := Subtype.ext (map_smul (solPlusToLp P lam) c y) }
    ⟨fun y₁ y₂ heq ↦ by
      have heq_lp : solPlusToLp P lam y₁ = solPlusToLp P lam y₂ := congrArg Subtype.val heq
      have hdiff : (solPlusToLp P lam (y₁ - y₂) : ℝ → Vec m) =ᵐ[
          volume.restrict (Set.Ioi (0 : ℝ))] 0 := by
        rw [map_sub, heq_lp, sub_self]
        exact Lp.coeFn_zero _ _ _
      have hae : (y₁.1 - y₂.1 : ℝ → Vec m) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 :=
        (coeFn_solPlusToLp_ae P lam (y₁ - y₂)).symm.trans hdiff
      have hy1 := (mem_solPlusSubmodule_iff (P := P) (lam := lam)).mp y₁.2
      have hy2 := (mem_solPlusSubmodule_iff (P := P) (lam := lam)).mp y₂.2
      have hy0 : y₁.1 - y₂.1 = 0 := eq_zero_of_isODESolution_ae_eq_zero_Ioi hn hP_cont
        (mem_solSubmodule_iff.mp ((solSubmodule P lam).sub_mem
          (mem_solSubmodule_iff.mpr hy1.1) (mem_solSubmodule_iff.mpr hy2.1))) hae
      exact Subtype.ext (sub_eq_zero.mp hy0),
    fun f ↦ by
      have hf : (f : Lp (Vec m) 2 (volume.restrict (Set.Ioi (0 : ℝ)))) ∈
          LinearMap.range (solPlusToLp P lam) := by
        rw [← solPlusLpSubmodule_eq_range_solPlusToLp]
        exact f.2
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hf
      exact ⟨y, Subtype.ext hy⟩⟩

/-- Coercion action of `solPlusToLpEquiv`. -/
@[simp, grind =]
theorem solPlusToLpEquiv_apply_coe {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (lam : ℂ) (y : solPlusSubmodule P lam) :
    (solPlusToLpEquiv P hn hP_cont lam y : Lp (Vec m) 2 (volume.restrict (Set.Ioi (0 : ℝ)))) =
      solPlusToLp P lam y := by rfl

/-- Linear equivalence from `solMinusSubmodule P lam` onto its `L²(-∞, 0; ℂᵐ)` image
`solMinusLpSubmodule P lam` (`0 < n`, continuous `P`). -/
def solMinusToLpEquiv {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (lam : ℂ) : solMinusSubmodule P lam ≃ₗ[ℂ] solMinusLpSubmodule P lam :=
  LinearEquiv.ofBijective
    { toFun y := ⟨solMinusToLp P lam y, by
        rw [solMinusLpSubmodule_eq_range_solMinusToLp]
        exact LinearMap.mem_range.mpr ⟨y, rfl⟩⟩
      map_add' y₁ y₂ := Subtype.ext (map_add (solMinusToLp P lam) y₁ y₂)
      map_smul' c y := Subtype.ext (map_smul (solMinusToLp P lam) c y) }
    ⟨fun y₁ y₂ heq ↦ by
      have heq_lp : solMinusToLp P lam y₁ = solMinusToLp P lam y₂ := congrArg Subtype.val heq
      have hdiff : (solMinusToLp P lam (y₁ - y₂) : ℝ → Vec m) =ᵐ[
          volume.restrict (Set.Iio (0 : ℝ))] 0 := by
        rw [map_sub, heq_lp, sub_self]
        exact Lp.coeFn_zero _ _ _
      have hae : (y₁.1 - y₂.1 : ℝ → Vec m) =ᵐ[volume.restrict (Set.Iio (0 : ℝ))] 0 :=
        (coeFn_solMinusToLp_ae P lam (y₁ - y₂)).symm.trans hdiff
      have hy1 := (mem_solMinusSubmodule_iff (P := P) (lam := lam)).mp y₁.2
      have hy2 := (mem_solMinusSubmodule_iff (P := P) (lam := lam)).mp y₂.2
      have hy0 : y₁.1 - y₂.1 = 0 := eq_zero_of_isODESolution_ae_eq_zero_Iio hn hP_cont
        (mem_solSubmodule_iff.mp ((solSubmodule P lam).sub_mem
          (mem_solSubmodule_iff.mpr hy1.1) (mem_solSubmodule_iff.mpr hy2.1))) hae
      exact Subtype.ext (sub_eq_zero.mp hy0),
    fun f ↦ by
      have hf : (f : Lp (Vec m) 2 (volume.restrict (Set.Iio (0 : ℝ)))) ∈
          LinearMap.range (solMinusToLp P lam) := by
        rw [← solMinusLpSubmodule_eq_range_solMinusToLp]
        exact f.2
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hf
      exact ⟨y, Subtype.ext hy⟩⟩

/-- Coercion action of `solMinusToLpEquiv`. -/
@[simp, grind =]
theorem solMinusToLpEquiv_apply_coe {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (lam : ℂ) (y : solMinusSubmodule P lam) :
    (solMinusToLpEquiv P hn hP_cont lam y : Lp (Vec m) 2 (volume.restrict (Set.Iio (0 : ℝ)))) =
      solMinusToLp P lam y := by rfl

/-- Naturality of the classical-to-`L²` equivalences under PT-conjugate reflection for
real `lam`. -/
theorem solMinusToLpEquiv_solSubmoduleConjReflectEquiv {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (hP : IsPTSymmetric P) (lam : ℝ) (y : solPlusSubmodule P (lam : ℂ)) :
    solMinusToLpEquiv P hn hP_cont (lam : ℂ) (solSubmoduleConjReflectEquiv hP lam y) =
      solLpConjReflectEquiv hP lam (solPlusToLpEquiv P hn hP_cont (lam : ℂ) y) := by
  rw [Subtype.ext_iff, solMinusToLpEquiv_apply_coe, solLpConjReflectEquiv_apply_coe,
    solPlusToLpEquiv_apply_coe]
  apply Lp.ext
  have h1 := coeFn_solMinusToLp_ae P (lam : ℂ) (solSubmoduleConjReflectEquiv hP lam y)
  have h2 := coeFn_lpConjReflectEquiv_ae (solPlusToLp P (lam : ℂ) y)
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
  have hmp : MeasurePreserving (fun x : ℝ ↦ -x)
      (volume.restrict (Set.Iio (0 : ℝ))) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [← hpre]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage measurableSet_Ioi
  have h3 := hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_solPlusToLp_ae P (lam : ℂ) y)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  refine hx1.trans ?_
  rw [solSubmoduleConjReflectEquiv_apply_coe, ptReflect_apply]
  exact (congrArg (vecConj m) hx3.symm).trans hx2.symm

end HalfLineEquiv

/-! ### 4. Joint Non-Vacuity Witness (`n = 3`, `m = 3`) -/

section NonVacuityWitness

/-- Explicit non-constant, non-diagonal, `1`-periodic PT-symmetric `3 × 3` matrix coefficient
family of differential order `n = 3`. -/
def examplePTMatrixCoeffs : Fin 3 → ℝ → Matrix (Fin 3) (Fin 3) ℂ
  | _, x =>
      Matrix.of fun i j ↦
        if i = j then (Real.cos (2 * Real.pi * x) : ℂ)
        else Complex.exp (2 * Real.pi * Complex.I * x)

/-- Definitional entry formula for `examplePTMatrixCoeffs`. -/
@[simp, grind =]
theorem examplePTMatrixCoeffs_apply (k : Fin 3) (x : ℝ) (i j : Fin 3) :
    examplePTMatrixCoeffs k x i j =
      if i = j then (Real.cos (2 * Real.pi * x) : ℂ)
      else Complex.exp (2 * Real.pi * Complex.I * x) := by rfl

/-- Continuity of every matrix coefficient in `examplePTMatrixCoeffs`. -/
theorem continuous_examplePTMatrixCoeffs (k : Fin 3) :
    Continuous (examplePTMatrixCoeffs k) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases hij : i = j
  · simp only [examplePTMatrixCoeffs_apply, hij, ↓reduceIte]
    exact Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  · simp only [examplePTMatrixCoeffs_apply, hij, ↓reduceIte]
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- PT-symmetry and `1`-periodicity of `examplePTMatrixCoeffs`. -/
theorem isPTSymmetric_examplePTMatrixCoeffs : IsPTSymmetric examplePTMatrixCoeffs := by
  rw [isPTSymmetric_iff]
  intro k
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · ext i j
    simp only [examplePTMatrixCoeffs_apply]
    split_ifs with hij
    · congr 1
      rw [mul_add, mul_one, Real.cos_add_two_pi]
    · rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one]
  · ext i j
    simp only [examplePTMatrixCoeffs_apply, Matrix.map_apply, Complex.star_def]
    split_ifs with hij
    · rw [mul_neg, Real.cos_neg, Complex.conj_ofReal]
    · rw [Complex.ofReal_neg, mul_neg, ← Complex.exp_conj]
      simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]

/-- Joint intended-domain non-vacuity certificate: `examplePTMatrixCoeffs` is continuous,
`1`-periodic, PT-symmetric, genuinely matrix-valued (neither diagonal nor spatially constant),
has odd differential order `n = 3` and odd matrix size `m = 3`, and its whole-line operator
`diffOp` contains all of `ℝ` in its spectrum. -/
theorem examplePTMatrixCoeffs_witness :
    Odd 3 ∧ Odd 3 ∧ (∀ k, Continuous (examplePTMatrixCoeffs k)) ∧
      IsPTSymmetric examplePTMatrixCoeffs ∧
      (examplePTMatrixCoeffs 0 0 0 1 ≠ 0) ∧
      (examplePTMatrixCoeffs 0 0 ≠ examplePTMatrixCoeffs 0 (1 / 2)) ∧
      Set.range Complex.ofReal ⊆
        (diffOp examplePTMatrixCoeffs continuous_examplePTMatrixCoeffs
          isPTSymmetric_examplePTMatrixCoeffs.periodic).spectrum := by
  refine ⟨by decide, by decide, continuous_examplePTMatrixCoeffs,
    isPTSymmetric_examplePTMatrixCoeffs, ?_, ?_, ?_⟩
  · simp [examplePTMatrixCoeffs_apply]
  · intro h
    have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h
    simp only [examplePTMatrixCoeffs_apply, ↓reduceIte, mul_zero, Real.cos_zero,
      Complex.ofReal_one] at h0
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi, Complex.ofReal_neg,
      Complex.ofReal_one] at h0
    norm_num at h0
  · exact real_subset_diffOp_spectrum examplePTMatrixCoeffs continuous_examplePTMatrixCoeffs
      isPTSymmetric_examplePTMatrixCoeffs (by decide) (by decide)

end NonVacuityWitness

end Papers.arxiv_2303_08703

end
