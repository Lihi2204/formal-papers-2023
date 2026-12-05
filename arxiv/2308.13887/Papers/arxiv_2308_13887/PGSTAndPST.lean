module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Bhattacharjya, Hermie Monterde,
   Hiranmoy Pal, "Quantum walks on blow-up graphs", arXiv:2308.13887 (v1),
   https://arxiv.org/abs/2308.13887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2308_13887.StrongCospectrality

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Module
import Mathlib.Tactic.TFAE

/-!
# Pretty Good State Transfer and Perfect State Transfer in `blowUp 2 G`

This module formalizes Section 5 of Bikash Bhattacharjya, Hermie Monterde, and Hiranmoy Pal,
*Quantum walks on blow-up graphs* (`arXiv:2308.13887v1`), under standard Lean axioms.

## Main declarations

- **Theorem 3**:
  `Papers.arxiv_2308_13887.hasPrettyGoodStateTransfer_blowUp_two_iff`,
  `Papers.arxiv_2308_13887.hasPGSTWith_blowUp_two_tfae`.
- **Theorem 4**:
  `Papers.arxiv_2308_13887.hasPerfectStateTransfer_blowUp_two_iff`,
  `Papers.arxiv_2308_13887.hasPerfectStateTransfer_blowUp_two_tfae`,
  `Papers.arxiv_2308_13887.exists_squarefree_nat_mul_sq`,
  `Papers.arxiv_2308_13887.exists_squarefree_sqrt_of_eigenvalueSupport_rat_mul`.

## Source correspondence

Corresponds to `arXiv_Version_2.tex` (`arXiv:2308.13887v1`):
- Section 5:
  `hasPrettyGoodStateTransfer_blowUp_two_iff`, `hasPGSTWith_blowUp_two_tfae`,
  `hasPerfectStateTransfer_blowUp_two_iff`, `hasPerfectStateTransfer_blowUp_two_tfae`.
-/

public section

open Filter SimpleGraph
open scoped Matrix Kronecker Topology

namespace Papers.arxiv_2308_13887

/-! ### Pretty Good State Transfer and Perfect State Transfer in `blowUp 2 G` (Section 5) -/

section PGSTAndPST

private lemma tendsto_of_sum_weighted_tendsto_phase {ι : Type*} [Fintype ι] {w : ι → ℝ}
    {z : ℕ → ι → ℂ} {γ : ℂ} (hw_pos : ∀ i : ι, 0 < w i) (hw_sum : ∑ i : ι, w i = 1)
    (hz_norm : ∀ (k : ℕ) (i : ι), ‖z k i‖ = 1) (hγ_norm : ‖γ‖ = 1)
    (htend : Filter.Tendsto (fun k ↦ ∑ i : ι, z k i * (w i : ℂ)) Filter.atTop (𝓝 γ)) :
    ∀ i : ι, Filter.Tendsto (fun k ↦ z k i) Filter.atTop (𝓝 γ) := by
  have hγ_ne : γ ≠ 0 := fun h0 ↦ by simp [h0] at hγ_norm
  let u : ℕ → ι → ℂ := fun k i ↦ γ⁻¹ * z k i
  have hu_norm (k : ℕ) (i : ι) : ‖u k i‖ = 1 := by
    simp [u, norm_inv, hγ_norm, hz_norm k i]
  have hu_re_le (k : ℕ) (i : ι) : (u k i).re ≤ 1 :=
    (Complex.re_le_norm (u k i)).trans_eq (hu_norm k i)
  have hu_sum : Filter.Tendsto (fun k ↦ ∑ i : ι, u k i * (w i : ℂ)) Filter.atTop (𝓝 1) := by
    have hmul := (tendsto_const_nhds (x := γ⁻¹)).mul htend
    rw [inv_mul_cancel₀ hγ_ne] at hmul
    refine hmul.congr fun k ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [u]; ring
  have hre_sum : Filter.Tendsto (fun k ↦ ∑ i : ι, w i * (1 - (u k i).re)) Filter.atTop (𝓝 0) := by
    have hre := (Complex.continuous_re.tendsto 1).comp hu_sum
    simp only [Function.comp_def, Complex.one_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have hzero := (tendsto_const_nhds (x := (1 : ℝ))).sub hre
    rw [sub_self] at hzero
    refine hzero.congr fun k ↦ ?_
    conv_lhs => rw [← hw_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  intro i
  have hterm_tend : Filter.Tendsto (fun k ↦ w i * (1 - (u k i).re)) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ mul_nonneg (le_of_lt (hw_pos i)) (by linarith [hu_re_le k i]))
      (fun k ↦ ?_) hre_sum
    exact Finset.single_le_sum (f := fun j ↦ w j * (1 - (u k j).re))
      (fun j _ ↦ mul_nonneg (le_of_lt (hw_pos j)) (by linarith [hu_re_le k j]))
      (Finset.mem_univ i)
  have hre_tend : Filter.Tendsto (fun k ↦ (u k i).re) Filter.atTop (𝓝 1) := by
    have hdiv := hterm_tend.div_const (w i)
    rw [zero_div] at hdiv
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    rw [sub_zero] at h1
    refine h1.congr fun k ↦ ?_
    have hwi : w i ≠ 0 := ne_of_gt (hw_pos i)
    field_simp [hwi]
    ring
  have him_sq : Filter.Tendsto (fun k ↦ (u k i).im ^ 2) Filter.atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hre_tend.pow 2)
    rw [one_pow, sub_self] at h1
    refine h1.congr fun k ↦ ?_
    have hns := Complex.normSq_eq_norm_sq (u k i)
    rw [Complex.normSq_apply, hu_norm k i, one_pow, ← sq, ← sq] at hns
    linarith
  have hu_tend : Filter.Tendsto (fun k ↦ u k i) Filter.atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hnorm_sq : Filter.Tendsto (fun k ↦ ‖u k i - 1‖ ^ 2) Filter.atTop (𝓝 0) := by
      have hsum := ((hre_tend.sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2).add him_sq
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        at hsum
      refine hsum.congr fun k ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, sub_zero, ← sq, ← sq]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_sq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlt := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
    rw [Complex.dist_eq]
    nlinarith [norm_nonneg (u k i - 1)]
  have hz_tend := (tendsto_const_nhds (x := γ)).mul hu_tend
  rw [mul_one] at hz_tend
  refine hz_tend.congr fun k ↦ ?_
  dsimp [u]
  rw [mul_inv_cancel_left₀ hγ_ne]

private lemma eq_of_sum_weighted_eq_phase {ι : Type*} [Fintype ι] {w : ι → ℝ} {z : ι → ℂ} {γ : ℂ}
    (hw_pos : ∀ i : ι, 0 < w i) (hw_sum : ∑ i : ι, w i = 1) (hz_norm : ∀ i : ι, ‖z i‖ = 1)
    (hγ_norm : ‖γ‖ = 1) (heq : ∑ i : ι, z i * (w i : ℂ) = γ) :
    ∀ i : ι, z i = γ := fun i ↦
  tendsto_const_nhds_iff.mp
    (tendsto_of_sum_weighted_tendsto_phase hw_pos hw_sum (fun _ j ↦ hz_norm j) hγ_norm
      (by simp [heq]) i)

private lemma exists_odd_zmod_solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (a : ι → κ → ℤ) (r : κ → ι → ℤ)
    (hr : ∀ j₁ j₂ : κ, ∑ i : ι, r j₁ i * a i j₂ = if j₁ = j₂ then 1 else 0)
    (hparity : ∀ m : ι → ℤ, (∀ j : κ, ∑ i : ι, m i * a i j = 0) → Even (∑ i : ι, m i)) :
    ∃ p : κ → ℤ, ∀ i : ι, Odd (∑ j : κ, a i j * p j) := by
  classical
  let A₂ : Matrix ι κ (ZMod 2) := Matrix.of fun i j ↦ (a i j : ZMod 2)
  let f : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) := Matrix.mulVecLin A₂
  let R : Submodule (ZMod 2) (ι → ZMod 2) := LinearMap.range f
  let u₂ : ι → ZMod 2 := fun _ ↦ 1
  have hmem : u₂ ∈ R := by
    by_contra hnot
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl R
    have hu_mem : u₂ ∈ R ⊔ W := hW.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Submodule.mem_sup.mp hu_mem
    have hy2_ne : y₂ ≠ 0 := by
      intro h0
      rw [h0, add_zero] at hy12
      exact hnot (hy12 ▸ hy₁)
    have hdot_pos : ∃ i₀ : ι, y₂ i₀ = 1 := by
      by_contra hall
      push Not at hall
      apply hy2_ne
      ext i
      have h01 : y₂ i = 0 ∨ y₂ i = 1 := by
        have hlt := ZMod.val_lt (y₂ i)
        have hval : ((ZMod.val (y₂ i) : ℕ) : ZMod 2) = y₂ i := ZMod.natCast_zmod_val (y₂ i)
        interval_cases h : ZMod.val (y₂ i)
        · left; exact hval.symm
        · right; exact hval.symm
      rcases h01 with h0 | h1
      · exact h0
      · exact absurd h1 (hall i)
    obtain ⟨i₀, hi₀⟩ := hdot_pos
    let projW : (ι → ZMod 2) →ₗ[ZMod 2] W := W.projectionOnto R hW.symm
    let φ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj i₀).comp (W.subtype.comp projW)
    let m₂ : ι → ZMod 2 := fun i ↦ φ (Pi.single i 1)
    have hφ_apply (x : ι → ZMod 2) : φ x = ∑ i : ι, m₂ i * x i := by
      have hx : x = ∑ i : ι, x i • Pi.single i (1 : ZMod 2) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [m₂, smul_eq_mul, mul_comm]
    have hφ_range (z : ι → ZMod 2) (hz : z ∈ R) : φ z = 0 := by
      have hp : projW z = 0 := Submodule.projectionOnto_apply_right hW.symm ⟨z, hz⟩
      simp [φ, hp]
    have hφ_W (w : W) : φ w.1 = w.1 i₀ := by
      have hp : projW w.1 = w := Submodule.projectionOnto_apply_left hW.symm w
      simp [φ, hp]
    have hm₂_ker (j : κ) : ∑ i : ι, m₂ i * (a i j : ZMod 2) = 0 := by
      have hcol : f (Pi.single j 1) ∈ R := LinearMap.mem_range_self f _
      have h0 := hφ_range _ hcol
      rw [hφ_apply] at h0
      simpa [f, A₂, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply] using h0
    have hm₂_sum : ∑ i : ι, m₂ i = 1 := by
      have hu_eq : u₂ = y₁ + y₂ := hy12.symm
      have hφu : φ u₂ = 1 := by
        rw [hu_eq, map_add, hφ_range y₁ hy₁, zero_add, hφ_W ⟨y₂, hy₂⟩]
        exact hi₀
      rw [hφ_apply] at hφu
      simpa [u₂] using hφu
    let mtilde : ι → ℤ := fun i ↦ ZMod.val (m₂ i)
    have hmtilde_cast (i : ι) : (mtilde i : ZMod 2) = m₂ i := ZMod.natCast_zmod_val (m₂ i)
    have hdiv2 (j : κ) : (2 : ℤ) ∣ ∑ i : ι, mtilde i * a i j := by
      change ((2 : ℕ) : ℤ) ∣ ∑ i : ι, mtilde i * a i j
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp_rw [hmtilde_cast]
      exact hm₂_ker j
    choose q hq using hdiv2
    let m : ι → ℤ := fun i ↦ mtilde i - 2 * ∑ j : κ, q j * r j i
    have hm_ker (j₀ : κ) : ∑ i : ι, m i * a i j₀ = 0 := by
      simp only [m, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
      have hswap : ∑ i : ι, (2 * ∑ j : κ, q j * (r j i * a i j₀)) =
          2 * ∑ j : κ, q j * ∑ i : ι, r j i * a i j₀ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hswap, hq j₀]
      simp [hr]
    obtain ⟨k, hk⟩ := hparity m hm_ker
    have hmod : ((∑ i : ι, m i : ℤ) : ZMod 2) = 0 := by
      rw [hk]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      have hsum_k : (k : ZMod 2) + (k : ZMod 2) = (2 : ZMod 2) * (k : ZMod 2) := by ring
      rw [hsum_k, h2, zero_mul]
    have hmod' : ((∑ i : ι, m i : ℤ) : ZMod 2) = 1 := by
      simp only [m, Int.cast_sum, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
        Finset.sum_sub_distrib]
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp_rw [hmtilde_cast, h2, zero_mul, Finset.sum_const_zero, sub_zero]
      exact hm₂_sum
    rw [hmod] at hmod'
    exact absurd hmod' zero_ne_one
  obtain ⟨p₂, hp₂⟩ := hmem
  refine ⟨fun j ↦ (ZMod.val (p₂ j) : ℤ), fun i ↦ ?_⟩
  rw [← ZMod.intCast_eq_one_iff_odd]
  have hi := congrFun hp₂ i
  simp only [f, A₂, u₂, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply] at hi
  push_cast
  simp_rw [ZMod.natCast_zmod_val]
  exact hi

private lemma abs_sin_le_abs (t : ℝ) : |Real.sin t| ≤ |t| :=
  Real.abs_sin_le_abs

private lemma norm_exp_I_mul_sub_exp_I_mul_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have hident : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      2 * Complex.I * Complex.sin (((x - y) / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((x + y) / 2 : ℝ) : ℂ)) := by
    rw [Complex.sin]
    set z : ℂ := (((x - y) / 2 : ℝ) : ℂ)
    have he1 : Complex.exp (z * Complex.I) *
        Complex.exp (Complex.I * (((x + y) / 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp [z]; push_cast; ring
    have he2 : Complex.exp (-z * Complex.I) *
        Complex.exp (Complex.I * (((x + y) / 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (y : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp [z]; push_cast; ring
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))
        = (Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I)) *
            Complex.exp (Complex.I * (((x + y) / 2 : ℝ) : ℂ)) := by
          rw [sub_mul, he1, he2]
      _ = 2 * Complex.I * ((Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) *
            Complex.I / 2) * Complex.exp (Complex.I * (((x + y) / 2 : ℝ) : ℂ)) := by
          have : 2 * Complex.I * ((Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) *
              Complex.I / 2) = Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I) := by
            linear_combination
              (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * hI2
          rw [this]
  rw [hident, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs,
    show Complex.I * (((x + y) / 2 : ℝ) : ℂ) = (((x + y) / 2 : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsin := abs_sin_le_abs ((x - y) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (a : ι → ℂ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (a i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Theorem 3, phase restriction**: For `u` with `0 ∉ G.eigenvalueSupport u`,
`(blowUp 2 G)` exhibits PGST between `(0, u)` and `(1, u)` if and only if it exhibits PGST
between `(0, u)` and `(1, u)` with phase factor `-1`. -/
theorem hasPrettyGoodStateTransfer_blowUp_two_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V} (h0 : (0 : ℝ) ∉ G.eigenvalueSupport u) :
    (blowUp 2 G).HasPrettyGoodStateTransfer (0, u) (1, u) ↔
      ∃ τ : ℕ → ℝ, (blowUp 2 G).HasPGSTWith (0, u) (1, u) (-1) τ := by
  rw [hasPrettyGoodStateTransfer_def]
  constructor
  · rintro ⟨γ, τ, hpgst⟩
    have hneg0 : (blowUp 2 G).spectralProj 0 (0, u) (1, u) =
        -(blowUp 2 G).spectralProj 0 (0, u) (0, u) := by
      have hp0 : (blowUp 2 G).spectralProj 0 =
          1 - ((1 : ℝ) / 2) • (allOnesZMod 2 ℝ ⊗ₖ (1 - G.spectralProj 0)) :=
        spectralProj_blowUp_zero G
      have h01 : ((0, u) : ZMod 2 × V) ≠ (1, u) := fun h ↦ by cases h
      have hdiag : G.spectralProj 0 u u = 0 :=
        not_not.mp ((G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u 0).not.mp h0)
      simp only [hp0, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne h01,
        Matrix.smul_apply, Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul, smul_eq_mul,
        hdiag]
      norm_num
    have hmem0 : (0 : ℝ) ∈ (blowUp 2 G).eigenvalueSupport (0, u) := by
      rw [eigenvalueSupport_blowUp (le_rfl : 2 ≤ 2) G 0 u]
      exact Finset.mem_insert_self 0 _
    have hlim := hpgst.tendsto_exp_of_spectralProj_apply_eq_neg hmem0 hneg0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hlim
    have hγ : γ = -1 := neg_eq_iff_eq_neg.mp (tendsto_nhds_unique tendsto_const_nhds hlim).symm
    exact ⟨τ, hγ ▸ hpgst⟩
  · rintro ⟨τ, hpgst⟩
    exact ⟨-1, τ, hpgst⟩

/-- **Theorem 3**: Four-way equivalence characterizing PGST between `(0, u)`
and `(1, u)` in `blowUp 2 G` when `0 ∉ G.eigenvalueSupport u`. -/
theorem hasPGSTWith_blowUp_two_tfae {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V} (h0 : (0 : ℝ) ∉ G.eigenvalueSupport u) :
    [ ∃ τ : ℕ → ℝ, (blowUp 2 G).HasPGSTWith (0, u) (1, u) (-1) τ,
      ∃ τ : ℕ → ℝ, ∀ θ ∈ G.eigenvalueSupport u,
        Filter.Tendsto (fun k ↦ Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ k : ℂ)))
          Filter.atTop (𝓝 (-1)),
      ∃ τ : ℕ → ℝ, Filter.Tendsto (fun k ↦ G.quantumWalk (τ k) u u) Filter.atTop (𝓝 (-1)),
      ∀ m : G.eigenvalueSupport u → ℤ,
        (∑ θ : G.eigenvalueSupport u, (m θ : ℝ) * θ.1 = 0) →
        Even (∑ θ : G.eigenvalueSupport u, m θ) ].TFAE := by
  have h12 : (∃ τ : ℕ → ℝ, (blowUp 2 G).HasPGSTWith (0, u) (1, u) (-1) τ) →
      (∃ τ : ℕ → ℝ, ∀ θ ∈ G.eigenvalueSupport u,
        Filter.Tendsto (fun k ↦ Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ k : ℂ)))
          Filter.atTop (𝓝 (-1))) := by
    rintro ⟨τ, hpgst⟩
    refine ⟨τ, fun θ hθ ↦ ?_⟩
    have hθ0 : θ ≠ 0 := fun h ↦ h0 (h ▸ hθ)
    have hmem2 : ((2 : ℕ) : ℝ) * θ ∈ (blowUp 2 G).eigenvalueSupport (0, u) := by
      rw [eigenvalueSupport_blowUp (le_rfl : 2 ≤ 2) G 0 u]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hθ)
    have heq_proj : (blowUp 2 G).spectralProj (((2 : ℕ) : ℝ) * θ) (0, u) (1, u) =
        (blowUp 2 G).spectralProj (((2 : ℕ) : ℝ) * θ) (0, u) (0, u) := by
      rw [spectralProj_blowUp_mul_of_ne_zero (n := 2) G hθ0]
      simp
    have hlim := hpgst.tendsto_exp_of_spectralProj_apply_eq hmem2 heq_proj
    have hconj := (continuous_star.tendsto (-1 : ℂ)).comp hlim
    rw [star_neg, star_one] at hconj
    refine hconj.congr fun k ↦ ?_
    simp only [Function.comp_def, Complex.star_def, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_natCast,
      map_natCast]
    congr 1; ring
  have h21 : (∃ τ : ℕ → ℝ, ∀ θ ∈ G.eigenvalueSupport u,
        Filter.Tendsto (fun k ↦ Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ k : ℂ)))
          Filter.atTop (𝓝 (-1))) →
      (∃ τ : ℕ → ℝ, (blowUp 2 G).HasPGSTWith (0, u) (1, u) (-1) τ) := by
    rintro ⟨τ, hlim⟩
    have h01 : ((0 : ZMod 2), u) ≠ (1, u) := fun h ↦ by cases h
    refine ⟨τ, ?_⟩
    rw [hasPGSTWith_def]
    refine ⟨h01, by simp, ?_⟩
    have hwalk (k : ℕ) : (blowUp 2 G).quantumWalk (τ k) (0, u) (1, u) =
        ((1 : ℂ) / 2) * ∑ θ ∈ G.eigenvalueSupport u,
          (star (Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ k : ℂ))) - 1) *
            (G.spectralProj θ u u : ℂ) := by
      rw [quantumWalk_blowUp_apply_of_ne (le_rfl : 2 ≤ 2) G (τ k) (by decide : (0 : ZMod 2) ≠ 1) u]
      congr 1
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      congr 2
      simp only [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, map_ofNat]
      congr 1; ring
    simp_rw [hwalk]
    have hsum_tend : Filter.Tendsto
        (fun k ↦ ∑ θ ∈ G.eigenvalueSupport u,
          (star (Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ k : ℂ))) - 1) *
            (G.spectralProj θ u u : ℂ))
        Filter.atTop
        (𝓝 (∑ θ ∈ G.eigenvalueSupport u, (star (-1 : ℂ) - 1) * (G.spectralProj θ u u : ℂ))) :=
      tendsto_sum_atTop _ _ _ fun θ hθ ↦
        (((continuous_star.tendsto (-1 : ℂ)).comp (hlim θ hθ)).sub tendsto_const_nhds).mul
          tendsto_const_nhds
    have htarget : ((1 : ℂ) / 2) *
        ∑ θ ∈ G.eigenvalueSupport u, (star (-1 : ℂ) - 1) * (G.spectralProj θ u u : ℂ) = -1 := by
      have hdiag_sum : ∑ θ ∈ G.eigenvalueSupport u, (G.spectralProj θ u u : ℂ) = 1 := by
        exact_mod_cast G.sum_spectralProj_eigenvalueSupport_diag u
      rw [← Finset.mul_sum, hdiag_sum]
      norm_num
    rw [← htarget]
    exact tendsto_const_nhds.mul hsum_tend
  have h23 : (∃ τ : ℕ → ℝ, ∀ θ ∈ G.eigenvalueSupport u,
        Filter.Tendsto (fun k ↦ Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ k : ℂ)))
          Filter.atTop (𝓝 (-1))) →
      (∃ τ : ℕ → ℝ, Filter.Tendsto (fun k ↦ G.quantumWalk (τ k) u u) Filter.atTop (𝓝 (-1))) := by
    rintro ⟨τ, hlim⟩
    refine ⟨fun k ↦ -2 * τ k, ?_⟩
    simp_rw [G.quantumWalk_apply_eq_sum_eigenvalueSupport]
    have htarget : ∑ θ ∈ G.eigenvalueSupport u, (-1 : ℂ) * (G.spectralProj θ u u : ℂ) = -1 := by
      have hdiag_sum : ∑ θ ∈ G.eigenvalueSupport u, (G.spectralProj θ u u : ℂ) = 1 := by
        exact_mod_cast G.sum_spectralProj_eigenvalueSupport_diag u
      rw [← Finset.mul_sum, hdiag_sum, mul_one]
    rw [← htarget]
    refine tendsto_sum_atTop _ _ _ fun θ hθ ↦ ?_
    have heq (k : ℕ) : Complex.exp (Complex.I * ((-2 * τ k : ℝ) : ℂ) * (θ : ℂ)) =
        Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ k : ℂ)) := by
      congr 1; push_cast; ring
    simp_rw [heq]
    exact (hlim θ hθ).mul tendsto_const_nhds
  have h32 : (∃ τ : ℕ → ℝ,
        Filter.Tendsto (fun k ↦ G.quantumWalk (τ k) u u) Filter.atTop (𝓝 (-1))) →
      (∃ τ : ℕ → ℝ, ∀ θ ∈ G.eigenvalueSupport u,
        Filter.Tendsto (fun k ↦ Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ k : ℂ)))
          Filter.atTop (𝓝 (-1))) := by
    rintro ⟨σ, htend⟩
    simp_rw [G.quantumWalk_apply_eq_sum_eigenvalueSupport] at htend
    have hsum_w : ∑ θ : G.eigenvalueSupport u, G.spectralProj θ.1 u u = 1 := by
      change ∑ θ ∈ (G.eigenvalueSupport u).attach, G.spectralProj θ.1 u u = 1
      rw [Finset.sum_attach (G.eigenvalueSupport u) (fun θ ↦ G.spectralProj θ u u)]
      exact G.sum_spectralProj_eigenvalueSupport_diag u
    have htend' : Filter.Tendsto
        (fun k ↦ ∑ θ : G.eigenvalueSupport u,
          Complex.exp (Complex.I * (σ k : ℂ) * (θ.1 : ℂ)) * (G.spectralProj θ.1 u u : ℂ))
        Filter.atTop (𝓝 (-1)) := by
      refine htend.congr fun k ↦ ?_
      change ∑ θ ∈ G.eigenvalueSupport u,
          Complex.exp (Complex.I * (σ k : ℂ) * (θ : ℂ)) * (G.spectralProj θ u u : ℂ) =
        ∑ θ ∈ (G.eigenvalueSupport u).attach,
          Complex.exp (Complex.I * (σ k : ℂ) * (θ.1 : ℂ)) * (G.spectralProj θ.1 u u : ℂ)
      exact (Finset.sum_attach (G.eigenvalueSupport u)
        (fun θ ↦ Complex.exp (Complex.I * (σ k : ℂ) * (θ : ℂ)) * (G.spectralProj θ u u : ℂ))).symm
    have hconv := tendsto_of_sum_weighted_tendsto_phase
      (w := fun θ : G.eigenvalueSupport u ↦ G.spectralProj θ.1 u u)
      (z := fun (k : ℕ) (θ : G.eigenvalueSupport u) ↦
        Complex.exp (Complex.I * (σ k : ℂ) * (θ.1 : ℂ)))
      (fun θ ↦ (G.mem_eigenvalueSupport_iff_spectralProj_diag_pos u θ.1).mp θ.2)
      hsum_w
      (fun k θ ↦ by
        rw [show Complex.I * (σ k : ℂ) * (θ.1 : ℂ) = ((σ k * θ.1 : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I])
      (by simp)
      htend'
    refine ⟨fun k ↦ -σ k / 2, fun θ hθ ↦ ?_⟩
    have heq (k : ℕ) : Complex.exp (-2 * Complex.I * (θ : ℂ) * ((-σ k / 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (σ k : ℂ) * (θ : ℂ)) := by
      congr 1; push_cast; ring
    simp_rw [heq]
    exact hconv ⟨θ, hθ⟩
  have h24 : (∃ τ : ℕ → ℝ, ∀ θ ∈ G.eigenvalueSupport u,
        Filter.Tendsto (fun k ↦ Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ k : ℂ)))
          Filter.atTop (𝓝 (-1))) →
      (∀ m : G.eigenvalueSupport u → ℤ,
        (∑ θ : G.eigenvalueSupport u, (m θ : ℝ) * θ.1 = 0) →
        Even (∑ θ : G.eigenvalueSupport u, m θ)) := by
    rintro ⟨τ, hlim⟩ m hm0
    have hprod_tend (s : Finset (G.eigenvalueSupport u)) : Filter.Tendsto
        (fun k ↦ ∏ θ ∈ s, (Complex.exp (-2 * Complex.I * (θ.1 : ℂ) * (τ k : ℂ))) ^ (m θ))
        Filter.atTop (𝓝 (∏ θ ∈ s, (-1 : ℂ) ^ (m θ))) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        have ha_lim :=
          (hlim a.1 a.2).zpow₀ (m a) (Or.inl (by norm_num : (-1 : ℂ) ≠ 0))
        exact ha_lim.mul ih
    have hprod_lim := hprod_tend Finset.univ
    have hprod_one (k : ℕ) :
        ∏ θ : G.eigenvalueSupport u,
          (Complex.exp (-2 * Complex.I * (θ.1 : ℂ) * (τ k : ℂ))) ^ (m θ) = 1 := by
      simp_rw [← Complex.exp_int_mul]
      rw [← Complex.exp_sum]
      have hexp0 : ∑ θ : G.eigenvalueSupport u,
          (m θ : ℂ) * (-2 * Complex.I * (θ.1 : ℂ) * (τ k : ℂ)) = 0 := by
        have hfactor : ∑ θ : G.eigenvalueSupport u,
            (m θ : ℂ) * (-2 * Complex.I * (θ.1 : ℂ) * (τ k : ℂ)) =
          (-2 * Complex.I * (τ k : ℂ)) *
            ((∑ θ : G.eigenvalueSupport u, (m θ : ℝ) * θ.1 : ℝ) : ℂ) := by
          push_cast
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun θ _ ↦ by ring
        rw [hfactor, hm0, Complex.ofReal_zero, mul_zero]
      rw [hexp0, Complex.exp_zero]
    have hprod_zpow (s : Finset (G.eigenvalueSupport u)) :
        ∏ θ ∈ s, (-1 : ℂ) ^ (m θ) = (-1 : ℂ) ^ (∑ θ ∈ s, m θ) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
          zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have hpow_eq : (-1 : ℂ) ^ (∑ θ : G.eigenvalueSupport u, m θ) = 1 := by
      rw [← hprod_zpow Finset.univ]
      exact tendsto_nhds_unique hprod_lim (by simp_rw [hprod_one]; exact tendsto_const_nhds)
    rcases Int.even_or_odd (∑ θ : G.eigenvalueSupport u, m θ) with hev | hodd
    · exact hev
    · rw [hodd.neg_one_zpow] at hpow_eq
      norm_num at hpow_eq
  have h42 : (∀ m : G.eigenvalueSupport u → ℤ,
        (∑ θ : G.eigenvalueSupport u, (m θ : ℝ) * θ.1 = 0) →
        Even (∑ θ : G.eigenvalueSupport u, m θ)) →
      (∃ τ : ℕ → ℝ, ∀ θ ∈ G.eigenvalueSupport u,
        Filter.Tendsto (fun k ↦ Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ k : ℂ)))
          Filter.atTop (𝓝 (-1))) := by
    intro hparity
    let S := G.eigenvalueSupport u
    let Λ : Submodule ℤ ℝ := Submodule.span ℤ (Set.range (Subtype.val : S → ℝ))
    have hΛ_fg : Λ.FG := Submodule.fg_span (Set.finite_range _)
    have : Module.Finite ℤ Λ := Module.Finite.iff_fg.mpr hΛ_fg
    have : Module.Free ℤ Λ := Module.free_of_finite_type_torsion_free'
    let κ := Module.Free.ChooseBasisIndex ℤ Λ
    let B : Module.Basis κ ℤ Λ := Module.Free.chooseBasis ℤ Λ
    let a : S → κ → ℤ := fun θ j ↦ B.repr ⟨θ.1, Submodule.subset_span ⟨θ, rfl⟩⟩ j
    have hθ_repr (θ : S) : θ.1 = ∑ j : κ, (a θ j : ℝ) * (B j : ℝ) := by
      have hB := B.sum_repr ⟨θ.1, Submodule.subset_span ⟨θ, rfl⟩⟩
      have hval := congrArg (Subtype.val : Λ → ℝ) hB
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, zsmul_eq_mul] at hval
      exact hval.symm
    have hB_span (j : κ) :
        ∃ rj : S → ℤ, ∑ θ : S, rj θ • (⟨θ.1, Submodule.subset_span ⟨θ, rfl⟩⟩ : Λ) = B j := by
      have hj_mem : (B j : ℝ) ∈ Submodule.span ℤ (Set.range (Subtype.val : S → ℝ)) := (B j).2
      rw [Submodule.mem_span_range_iff_exists_fun] at hj_mem
      obtain ⟨rj, hrj⟩ := hj_mem
      refine ⟨rj, Subtype.ext ?_⟩
      simpa using hrj
    choose r hr_eq using hB_span
    have hr_inv (j₁ j₂ : κ) : ∑ θ : S, r j₁ θ * a θ j₂ = if j₁ = j₂ then 1 else 0 := by
      have hrepr := congrArg (fun x : Λ ↦ Finsupp.lapply (R := ℤ) j₂ (B.repr x)) (hr_eq j₁)
      rw [map_sum] at hrepr
      have hlhs : Finsupp.lapply (R := ℤ) j₂
          (∑ θ : S, B.repr (r j₁ θ • (⟨θ.1, Submodule.subset_span ⟨θ, rfl⟩⟩ : Λ))) =
          ∑ θ : S, r j₁ θ * a θ j₂ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rw [map_zsmul, map_zsmul, smul_eq_mul]
        rfl
      have hrhs : Finsupp.lapply (R := ℤ) j₂ (B.repr (B j₁)) = if j₁ = j₂ then 1 else 0 := by
        rw [B.repr_self, Finsupp.lapply_apply, Finsupp.single_apply, eq_comm]
      exact hlhs.symm.trans (hrepr.trans hrhs)
    obtain ⟨p, hp_odd⟩ := exists_odd_zmod_solution a r hr_inv fun m hm_ker ↦ by
      refine hparity m ?_
      simp_rw [hθ_repr]
      calc ∑ θ : S, (m θ : ℝ) * ∑ j : κ, (a θ j : ℝ) * (B j : ℝ)
          = ∑ j : κ, ((∑ θ : S, m θ * a θ j : ℤ) : ℝ) * (B j : ℝ) := by
            push_cast
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun θ _ ↦ by ring
        _ = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [hm_ker j, Int.cast_zero, zero_mul]
    have hB_li_Z : LinearIndependent ℤ (fun j : κ ↦ (B j : ℝ)) :=
      B.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
    have hB_li_Q : LinearIndependent ℚ (fun j : κ ↦ (B j : ℝ)) :=
      (LinearIndependent.iff_fractionRing (R := ℤ) (K := ℚ)).mp hB_li_Z
    obtain ⟨θ₀, hθ₀⟩ := G.eigenvalueSupport_nonempty u
    have hΛ_ne_bot : Λ ≠ ⊥ := by
      intro hbot
      have hmem0 : (⟨θ₀, Submodule.subset_span ⟨⟨θ₀, hθ₀⟩, rfl⟩⟩ : Λ) = 0 := by
        rw [Submodule.eq_bot_iff] at hbot
        exact Subtype.ext (hbot θ₀ (Submodule.subset_span ⟨⟨θ₀, hθ₀⟩, rfl⟩))
      have hθ₀_eq : θ₀ = 0 := congrArg Subtype.val hmem0
      exact h0 (hθ₀_eq ▸ hθ₀)
    have : Nonempty κ := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      apply hΛ_ne_bot
      rw [Submodule.eq_bot_iff]
      rintro x hx
      have hx' := B.sum_repr ⟨x, hx⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hx'
      exact congrArg Subtype.val hx'.symm
    let j₀ : κ := Classical.arbitrary κ
    let b₀ : ℝ := (B j₀ : ℝ)
    have hb₀_ne : b₀ ≠ 0 := hB_li_Q.ne_zero j₀
    let κ' := {j : κ // j ≠ j₀}
    let β : κ' → ℝ := fun j ↦ (B j.1 : ℝ) / b₀
    have hβ_li : LinearIndependent ℚ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) β) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton] at hc
      have hmul : b₀ * (c (Sum.inl default) • (1 : ℝ) + ∑ j : κ', c (Sum.inr j) • β j) = 0 := by
        rw [show c (Sum.inl default) • (1 : ℝ) + ∑ j : κ', c (Sum.inr j) • β j = 0 from hc,
          mul_zero]
      have hcomb : ∑ j : κ, (if hj : j = j₀ then c (Sum.inl default) else c (Sum.inr ⟨j, hj⟩)) •
          (B j : ℝ) = 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        simp only [↓reduceDIte, b₀] at hmul ⊢
        have herase : ∑ j ∈ Finset.univ.erase j₀,
            (if hj : j = j₀ then c (Sum.inl default) else c (Sum.inr ⟨j, hj⟩)) • (B j : ℝ) =
          ∑ j : κ', c (Sum.inr j) • (B j.1 : ℝ) := by
          refine Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : κ'))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
            (fun j hj ↦ ?_)
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          simp [hne]
        rw [herase]
        have h1 (j : κ') : (c (Sum.inr j) : ℝ) * ((B j₀ : ℝ) * β j) =
            (c (Sum.inr j) : ℝ) * (B j.1 : ℝ) := by
          dsimp [β, b₀]
          rw [mul_div_cancel₀ _ hb₀_ne]
        simp only [Rat.smul_def, mul_one] at hmul ⊢
        rw [mul_add, Finset.mul_sum] at hmul
        rw [show (B j₀ : ℝ) * (c (Sum.inl ()) : ℝ) = (c (Sum.inl ()) : ℝ) * (B j₀ : ℝ) by ring]
          at hmul
        have h2 : ∑ x : κ', (B j₀ : ℝ) * ((c (Sum.inr x) : ℝ) * β x) =
            ∑ x : κ', (c (Sum.inr x) : ℝ) * (B x.1 : ℝ) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [← h1 x]; ring
        rw [h2] at hmul
        exact hmul
      have hc0 := Fintype.linearIndependent_iff.mp hB_li_Q _ hcomb
      rintro (x | j)
      · cases x; simpa using hc0 j₀
      · simpa [j.2] using hc0 j.1
    have happrox (k : ℕ) : ∃ t : ℝ, ∀ θ : S,
        ‖Complex.exp (-2 * Complex.I * (θ.1 : ℂ) * (t : ℂ)) - (-1)‖ < 1 / ((k : ℝ) + 1) := by
      let M : ℝ := 1 + ∑ θ : S, ∑ j : κ, |(a θ j : ℝ)|
      have hM_pos : 0 < M := by
        have hnn : 0 ≤ ∑ θ : S, ∑ j : κ, |(a θ j : ℝ)| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      let ε : ℝ := 1 / (2 * Real.pi * M * ((k : ℝ) + 1))
      have hε : 0 < ε := by positivity
      obtain ⟨q, r', hr'⟩ := kronecker_approx_of_linearIndependent β
        (fun j : κ' ↦ ((p j.1 : ℝ) - (p j₀ : ℝ) * β j) / 2) hβ_li hε
      let s : ℝ := (2 * (q : ℝ) + (p j₀ : ℝ)) / b₀
      refine ⟨-s * Real.pi / 2, fun θ ↦ ?_⟩
      let n_odd : ℤ := (∑ j : κ, a θ j * p j) +
        2 * (q * a θ j₀ + ∑ j : κ', a θ j.1 * r' j)
      have hn_odd : Odd n_odd := (hp_odd θ).add_even (even_two_mul _)
      have hdiff_bound : |s * θ.1 - (n_odd : ℝ)| < 1 / (Real.pi * ((k : ℝ) + 1)) := by
        have hdecomp : s * θ.1 - (n_odd : ℝ) =
            ∑ j : κ', (a θ j.1 : ℝ) * (2 * ((q : ℝ) * β j - (r' j : ℝ) -
              ((p j.1 : ℝ) - (p j₀ : ℝ) * β j) / 2)) := by
          rw [hθ_repr θ, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
          have herase : ∑ j ∈ Finset.univ.erase j₀, (a θ j : ℝ) * (B j : ℝ) =
              ∑ j : κ', (a θ j.1 : ℝ) * (B j.1 : ℝ) :=
            Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : κ'))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [herase]
          have hsum_p : (∑ j : κ, a θ j * p j : ℤ) =
              a θ j₀ * p j₀ + ∑ j : κ', a θ j.1 * p j.1 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
            congr 1
            exact Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : κ'))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
              (fun _ _ ↦ rfl)
          have hsb0 : s * (B j₀ : ℝ) = 2 * (q : ℝ) + (p j₀ : ℝ) := by
            dsimp [s, b₀]; exact div_mul_cancel₀ _ hb₀_ne
          have hsbj (j : κ') : s * (B j.1 : ℝ) = (2 * (q : ℝ) + (p j₀ : ℝ)) * β j := by
            dsimp [s, β]; ring
          simp only [n_odd, hsum_p, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum,
            mul_add, Finset.mul_sum]
          have hterm0 : s * ((a θ j₀ : ℝ) * (B j₀ : ℝ)) =
              (a θ j₀ : ℝ) * (2 * (q : ℝ) + (p j₀ : ℝ)) := by
            rw [mul_left_comm, hsb0]
          have htermj (j : κ') : s * ((a θ j.1 : ℝ) * (B j.1 : ℝ)) =
              (a θ j.1 : ℝ) * ((2 * (q : ℝ) + (p j₀ : ℝ)) * β j) := by
            rw [mul_left_comm, hsbj]
          simp_rw [hterm0, htermj]
          have hsub_sum :
              (∑ j : κ', (a θ j.1 : ℝ) * ((2 * (q : ℝ) + (p j₀ : ℝ)) * β j)) -
                ((∑ j : κ', (a θ j.1 : ℝ) * (p j.1 : ℝ)) +
                  ∑ j : κ', 2 * ((a θ j.1 : ℝ) * (r' j : ℝ))) =
              ∑ j : κ', (a θ j.1 : ℝ) * (2 * ((q : ℝ) * β j - (r' j : ℝ) -
                ((p j.1 : ℝ) - (p j₀ : ℝ) * β j) / 2)) := by
            rw [← sub_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          linarith
        have habs_le : |∑ j : κ', (a θ j.1 : ℝ) * (2 * ((q : ℝ) * β j - (r' j : ℝ) -
            ((p j.1 : ℝ) - (p j₀ : ℝ) * β j) / 2))| ≤
            (∑ j : κ', |(a θ j.1 : ℝ)|) * (2 * ε) := by
          calc |∑ j : κ', (a θ j.1 : ℝ) * (2 * ((q : ℝ) * β j - (r' j : ℝ) -
                  ((p j.1 : ℝ) - (p j₀ : ℝ) * β j) / 2))|
              ≤ ∑ j : κ', |(a θ j.1 : ℝ) * (2 * ((q : ℝ) * β j - (r' j : ℝ) -
                  ((p j.1 : ℝ) - (p j₀ : ℝ) * β j) / 2))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : κ', |(a θ j.1 : ℝ)| * (2 * ε) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_lt (hr' j))
                  (by norm_num)) (abs_nonneg _)
            _ = (∑ j : κ', |(a θ j.1 : ℝ)|) * (2 * ε) := (Finset.sum_mul _ _ _).symm
        have hsum_lt_M : ∑ j : κ', |(a θ j.1 : ℝ)| < M := by
          have hsub : ∑ j : κ', |(a θ j.1 : ℝ)| ≤ ∑ j : κ, |(a θ j : ℝ)| := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
            have herase : ∑ j ∈ Finset.univ.erase j₀, |(a θ j : ℝ)| =
                ∑ j : κ', |(a θ j.1 : ℝ)| :=
              Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : κ'))
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
                (fun _ _ ↦ rfl)
            linarith [abs_nonneg (a θ j₀ : ℝ)]
          have htheta_le : ∑ j : κ, |(a θ j : ℝ)| ≤ ∑ θ' : S, ∑ j : κ, |(a θ' j : ℝ)| :=
            Finset.single_le_sum (f := fun θ' : S ↦ ∑ j : κ, |(a θ' j : ℝ)|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ θ)
          change ∑ j : κ', |(a θ j.1 : ℝ)| < 1 + ∑ θ' : S, ∑ j : κ, |(a θ' j : ℝ)|
          linarith
        have hM_eq : M * (2 * ε) = 1 / (Real.pi * ((k : ℝ) + 1)) := by
          dsimp [ε]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hM0 : M ≠ 0 := ne_of_gt hM_pos
          have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpi, hM0, hk0]
        calc |s * θ.1 - (n_odd : ℝ)|
            = |∑ j : κ', (a θ j.1 : ℝ) * (2 * ((q : ℝ) * β j - (r' j : ℝ) -
                ((p j.1 : ℝ) - (p j₀ : ℝ) * β j) / 2))| := congrArg abs hdecomp
          _ ≤ (∑ j : κ', |(a θ j.1 : ℝ)|) * (2 * ε) := habs_le
          _ < M * (2 * ε) := mul_lt_mul_of_pos_right hsum_lt_M (by positivity)
          _ = 1 / (Real.pi * ((k : ℝ) + 1)) := hM_eq
      have hexp_odd : Complex.exp (Complex.I * (((n_odd : ℝ) * Real.pi : ℝ) : ℂ)) = -1 := by
        obtain ⟨m, hm⟩ := hn_odd
        rw [hm, show (((2 * m + 1 : ℤ) : ℝ) * Real.pi : ℝ) =
            (m : ℝ) * (2 * Real.pi) + Real.pi by push_cast; ring,
          Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_intCast,
          Complex.ofReal_mul, Complex.ofReal_ofNat,
          show Complex.I * ((m : ℂ) * (2 * (Real.pi : ℂ))) =
            (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
          Complex.exp_int_mul_two_pi_mul_I, one_mul,
          show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
      have hexp_arg : -2 * Complex.I * (θ.1 : ℂ) * ((-s * Real.pi / 2 : ℝ) : ℂ) =
          Complex.I * (((s * θ.1 * Real.pi : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hexp_arg, ← hexp_odd]
      have harg_diff : |s * θ.1 * Real.pi - (n_odd : ℝ) * Real.pi| =
          |s * θ.1 - (n_odd : ℝ)| * Real.pi := by
        rw [← sub_mul, abs_mul, abs_of_pos Real.pi_pos]
      calc ‖Complex.exp (Complex.I * (((s * θ.1 * Real.pi : ℝ) : ℂ))) -
              Complex.exp (Complex.I * (((n_odd : ℝ) * Real.pi : ℝ) : ℂ))‖
          ≤ |s * θ.1 * Real.pi - (n_odd : ℝ) * Real.pi| :=
            norm_exp_I_mul_sub_exp_I_mul_le _ _
        _ = |s * θ.1 - (n_odd : ℝ)| * Real.pi := harg_diff
        _ < (1 / (Real.pi * ((k : ℝ) + 1))) * Real.pi :=
            mul_lt_mul_of_pos_right hdiff_bound Real.pi_pos
        _ = 1 / ((k : ℝ) + 1) := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hpi, hk0]
    choose τ hτ using happrox
    refine ⟨τ, fun θ hθ ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hstep : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    rw [Complex.dist_eq]
    exact ((hτ k ⟨θ, hθ⟩).trans_le hstep).trans hN
  tfae_have 1 → 2 := h12
  tfae_have 2 → 1 := h21
  tfae_have 2 → 3 := h23
  tfae_have 3 → 2 := h32
  tfae_have 2 → 4 := h24
  tfae_have 4 → 2 := h42
  tfae_finish

/-- Factor a positive natural number `m` as `c ^ 2 * Δ` with `c > 0` and either `Δ = 1` or
`1 < Δ ∧ Squarefree Δ`. -/
theorem exists_squarefree_nat_mul_sq (m : ℕ) (hm : 0 < m) :
    ∃ c Δ : ℕ, 0 < c ∧ (Δ = 1 ∨ (1 < Δ ∧ Squarefree Δ)) ∧ m = c ^ 2 * Δ := by
  classical
  have hex : ∃ Δ : ℕ, ∃ c : ℕ, m = c ^ 2 * Δ := ⟨m, 1, by ring⟩
  let Δ : ℕ := Nat.find hex
  obtain ⟨c, hc⟩ := Nat.find_spec hex
  have hc_pos : 0 < c := by
    by_contra h0; have : c = 0 := by omega
    rw [this, zero_pow two_ne_zero, zero_mul] at hc; omega
  have hΔ_pos : 0 < Δ := by
    by_contra h0; have : Δ = 0 := by omega
    change m = c ^ 2 * Δ at hc
    rw [this, mul_zero] at hc; omega
  have hΔ_sqfree : Squarefree Δ := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx ⟨Δ', hΔ'⟩
    have hΔ'_pos : 0 < Δ' := by
      by_contra h0; have : Δ' = 0 := by omega
      rw [this, mul_zero] at hΔ'; omega
    have hx2 : 4 ≤ x * x := by have := hx.two_le; nlinarith
    have hlt : Δ' < Nat.find hex := by change Nat.find hex = x * x * Δ' at hΔ'; nlinarith
    exact Nat.find_min hex hlt ⟨c * x, by change m = c ^ 2 * Δ at hc; rw [hc, hΔ']; ring⟩
  refine ⟨c, Δ, hc_pos, ?_, hc⟩
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hΔ_pos) with h1 | h1
  · exact Or.inl h1.symm
  · exact Or.inr ⟨h1, hΔ_sqfree⟩

private lemma isIntegral_int_of_mem_charpoly_roots {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ}
    (hθ : θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset) : IsIntegral ℤ θ := by
  refine ⟨(G.adjMatrix ℤ).charpoly, Matrix.charpoly_monic _, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map]
  have hmap : (G.adjMatrix ℤ).map (algebraMap ℤ ℝ) = G.adjMatrix ℝ := by
    ext i j; by_cases h : G.Adj i j <;> simp [adjMatrix_apply, h]
  rw [hmap, ← Polynomial.IsRoot.def,
    ← Polynomial.mem_roots (Matrix.charpoly_monic (G.adjMatrix ℝ)).ne_zero]
  exact Multiset.mem_toFinset.mp hθ

private lemma int_of_isIntegral_rat {q : ℚ} (hq : IsIntegral ℤ q) : ∃ k : ℤ, (k : ℚ) = q := by
  obtain ⟨p, hp_monic, hp_eval⟩ := hq
  let n : ℕ := p.natDegree
  have hsum_deg : p = Polynomial.X ^ n +
      ∑ i ∈ Finset.range n, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range' p (n + 1) (Nat.lt_succ_self n)]
    rw [Finset.sum_range_succ, add_comm, show p.coeff n = 1 from hp_monic.leadingCoeff]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1, one_mul]
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hqn : q * (q.den : ℚ) = (q.num : ℚ) := by
    conv_lhs => arg 1; rw [← Rat.num_div_den q]
    exact div_mul_cancel₀ _ hden_ne
  have hterm (i : ℕ) (hi : i ∈ Finset.range n) : ((q.den : ℚ) ^ n) * ((p.coeff i : ℚ) * q ^ i) =
      (p.coeff i : ℚ) * (q.num : ℚ) ^ i * (q.den : ℚ) ^ (n - i) := by
    have hpow : (q.den : ℚ) ^ n = (q.den : ℚ) ^ (n - i) * (q.den : ℚ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt (Finset.mem_range.mp hi))]
    calc ((q.den : ℚ) ^ n) * ((p.coeff i : ℚ) * q ^ i)
        = (p.coeff i : ℚ) * (q * (q.den : ℚ)) ^ i * (q.den : ℚ) ^ (n - i) := by
            rw [hpow, mul_pow]; ring
      _ = (p.coeff i : ℚ) * (q.num : ℚ) ^ i * (q.den : ℚ) ^ (n - i) := by rw [hqn]
  have hlead : ((q.den : ℚ) ^ n) * q ^ n = (q.num : ℚ) ^ n := by
    rw [← mul_pow, mul_comm, hqn]
  have hz_sum : q.num ^ n + ∑ i ∈ Finset.range n,
      p.coeff i * q.num ^ i * (q.den : ℤ) ^ (n - i) = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← hlead, Finset.sum_congr rfl fun i hi ↦ (hterm i hi).symm, ← Finset.mul_sum, ← mul_add]
    have hev : q ^ n + ∑ i ∈ Finset.range n, (p.coeff i : ℚ) * q ^ i = 0 := by
      have hp_eval' : Polynomial.eval₂RingHom (algebraMap ℤ ℚ) q p = 0 := hp_eval
      conv_lhs at hp_eval' => rw [hsum_deg]
      simp only [map_add, map_pow, map_sum, map_mul, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, Polynomial.eval₂_C] at hp_eval'
      exact hp_eval'
    rw [hev, mul_zero]
  have hdvd_sum : (q.den : ℤ) ∣ ∑ i ∈ Finset.range n,
      p.coeff i * q.num ^ i * (q.den : ℤ) ^ (n - i) :=
    Finset.dvd_sum fun i hi ↦ dvd_mul_of_dvd_right
      (dvd_pow_self _ (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne') _
  have hdvd_num : q.den ∣ q.num.natAbs ^ n := by
    rw [← Int.natAbs_natCast q.den, ← Int.natAbs_pow]
    exact Int.natAbs_dvd_natAbs.mpr
      ((eq_neg_of_add_eq_zero_left hz_sum) ▸ dvd_neg.mpr hdvd_sum)
  have hden1 : q.den = 1 :=
    Nat.eq_one_of_dvd_one
      ((q.reduced.pow_left n).symm.dvd_of_dvd_mul_left (by simpa using hdvd_num))
  exact ⟨q.num, by rw [← Rat.num_div_den q, hden1]; simp⟩

private noncomputable def lagrangePoly {K : Type*} [Field K] [DecidableEq K]
    (S : Finset K) (α : K) : Polynomial K :=
  ∏ β ∈ S.erase α, (Polynomial.C (α - β)⁻¹ * (Polynomial.X - Polynomial.C β))

private lemma lagrangePoly_eval_self {K : Type*} [Field K] [DecidableEq K]
    (S : Finset K) (α : K) : (lagrangePoly S α).eval α = 1 := by
  rw [lagrangePoly, Polynomial.eval_prod]
  exact Finset.prod_eq_one fun β hβ ↦ by
    simp [inv_mul_cancel₀ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hβ).symm)]

private lemma lagrangePoly_eval_ne {K : Type*} [Field K] [DecidableEq K]
    (S : Finset K) (α γ : K) (hγ : γ ∈ S) (hγα : γ ≠ α) :
    (lagrangePoly S α).eval γ = 0 := by
  rw [lagrangePoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hγα, hγ⟩) (by simp)

private lemma lagrangePoly_map_algEquiv {F K : Type*} [Field F] [Field K] [Algebra F K]
    [DecidableEq K] (S : Finset K) (σ : K ≃ₐ[F] K) (hS : ∀ β ∈ S, σ β ∈ S) (α : K) :
    (lagrangePoly S α).map σ.toRingHom = lagrangePoly S (σ α) := by
  have himg : S.image σ = S := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr hS) (by rw [Finset.card_image_of_injective _ σ.injective])
  rw [lagrangePoly, lagrangePoly, Polynomial.map_prod]
  refine Finset.prod_bij (fun β _ ↦ σ β)
    (fun β hβ ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hβ).1 (σ.injective h), hS β (Finset.mem_erase.mp hβ).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun γ hγ ↦ let ⟨β, hβS, hβeq⟩ := Finset.mem_image.mp (himg.symm ▸ (Finset.mem_erase.mp hγ).2)
      ⟨β, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hγ).1 (hβeq.symm.trans (congrArg σ h)),
        hβS⟩, hβeq⟩)
    (fun β _ ↦ by simp [map_sub, map_inv₀])

private lemma aeval_adjMatrix_map {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L R : Type*} [CommRing L] [CommRing R]
    (f : L →+* R) (p : Polynomial L) :
    Polynomial.aeval (G.adjMatrix R) (p.map f) =
      (Polynomial.aeval (G.adjMatrix L) p).map f := by
  have hmat : f.mapMatrix (G.adjMatrix L) = G.adjMatrix R := by
    ext i j; by_cases h : G.Adj i j <;> simp [RingHom.mapMatrix_apply, adjMatrix_apply, h]
  have hring : f.mapMatrix.comp (algebraMap L (Matrix V V L)) =
      (algebraMap R (Matrix V V R)).comp f := by
    ext r i j; by_cases hij : i = j <;>
      simp [RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal, hij]
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, ← hmat, ← hring]
  exact (Polynomial.hom_eval₂ p (algebraMap L (Matrix V V L)) f.mapMatrix (G.adjMatrix L)).symm

private lemma rat_pow_eq_one_imp_sq_eq_one {q : ℚ} {N : ℕ} (hN : 0 < N) (hq : q ^ N = 1) :
    q ^ 2 = 1 := by
  have habs : |q| ^ N = 1 := by rw [← abs_pow, hq, abs_one]
  rcases lt_trichotomy |q| 1 with hlt | heq | hgt
  · exact absurd habs (ne_of_lt (pow_lt_one₀ (abs_nonneg q) hlt hN.ne'))
  · rw [← sq_abs, heq, one_pow]
  · exact absurd habs (ne_of_gt (one_lt_pow₀ hgt hN.ne'))

private lemma int_of_rat_sq_mul_squarefree_isIntegral {Δ : ℕ}
    (hΔ : Δ = 1 ∨ (1 < Δ ∧ Squarefree Δ)) {r : ℚ}
    (hi : IsIntegral ℤ ((r : ℝ) * Real.sqrt Δ)) : ∃ b : ℤ, (b : ℚ) = r := by
  have hΔ_sqfree : Squarefree Δ := by
    rcases hΔ with rfl | ⟨_, hs⟩
    · exact squarefree_one
    · exact hs
  have hsq_eq : ((r : ℝ) * Real.sqrt Δ) ^ 2 = (((r ^ 2 * (Δ : ℚ) : ℚ) : ℝ)) := by
    push_cast; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)]
  obtain ⟨k, hk⟩ := int_of_isIntegral_rat <|
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℝ)
      (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp (hsq_eq ▸ hi.pow 2)
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
  have hqr : r * (r.den : ℚ) = (r.num : ℚ) := by
    conv_lhs => arg 1; rw [← Rat.num_div_den r]
    exact div_mul_cancel₀ _ hden_ne
  have hz_eq : k * (r.den : ℤ) ^ 2 = r.num ^ 2 * (Δ : ℤ) := by
    apply Int.cast_injective (α := ℚ); push_cast
    rw [hk, mul_assoc, mul_comm (Δ : ℚ), ← mul_assoc, ← mul_pow, hqr]
  have hn_eq : k.natAbs * r.den ^ 2 = r.num.natAbs ^ 2 * Δ := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs hz_eq
  have hden1 : r.den = 1 := by
    by_contra hne
    let p : ℕ := r.den.minFac
    have hp_dvd : p ∣ r.den := Nat.minFac_dvd r.den
    have hp2_dvd : p * p ∣ r.num.natAbs ^ 2 * Δ := by
      rw [← hn_eq, ← sq]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hp_dvd 2) k.natAbs
    have hcop_sq : Nat.Coprime (r.num.natAbs ^ 2) (p * p) := by
      rw [← sq]; exact ((r.reduced.coprime_dvd_right hp_dvd).pow_left 2).pow_right 2
    exact (Nat.squarefree_iff_prime_squarefree.mp hΔ_sqfree) p (Nat.minFac_prime hne)
      (hcop_sq.symm.dvd_of_dvd_mul_left hp2_dvd)
  exact ⟨r.num, by rw [← Rat.num_div_den r, hden1]; simp⟩

/-- Galois-theoretic squarefree radical factorization for eigenvalue supports whose nonzero
elements are all rational multiples of a fixed `θ₀ ∈ G.eigenvalueSupport u`. -/
theorem exists_squarefree_sqrt_of_eigenvalueSupport_rat_mul {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {u : V} {θ₀ : ℝ}
    (hθ₀_supp : θ₀ ∈ G.eigenvalueSupport u) (hθ₀_ne : θ₀ ≠ 0)
    (hq : ∀ θ ∈ G.eigenvalueSupport u, ∃ q : ℚ, θ = (q : ℝ) * θ₀) :
    ∃ Δ : ℕ, (Δ = 1 ∨ (1 < Δ ∧ Squarefree Δ)) ∧
      ∃ b₀ : ℤ, b₀ ≠ 0 ∧ θ₀ = (b₀ : ℝ) * Real.sqrt Δ ∧
        ∀ θ ∈ G.eigenvalueSupport u, ∀ q : ℚ, θ = (q : ℝ) * θ₀ →
          ∃ b : ℤ, (b : ℚ) = q * b₀ ∧ θ = (b : ℝ) * Real.sqrt Δ := by
  classical
  let P : Polynomial ℚ := (G.adjMatrix ℚ).charpoly
  have hP_map : P.map (algebraMap ℚ ℝ) = (G.adjMatrix ℝ).charpoly := by
    rw [← Matrix.charpoly_map]
    congr 1; ext i j; by_cases h : G.Adj i j <;> simp [adjMatrix_apply, h]
  have hP_splits_R : (P.map (algebraMap ℚ ℝ)).Splits := by
    rw [hP_map, G.charpoly_adjMatrix_real_eq_prod]
    exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  let L := P.SplittingField
  let ι : L →ₐ[ℚ] ℝ := Polynomial.SplittingField.lift P hP_splits_R
  let S_L : Finset L := (P.map (algebraMap ℚ L)).roots.toFinset
  have hP_monic_L : (P.map (algebraMap ℚ L)).Monic := (Matrix.charpoly_monic _).map _
  have hP_ne0_L : P.map (algebraMap ℚ L) ≠ 0 := hP_monic_L.ne_zero
  have hP_prod_L : P.map (algebraMap ℚ L) =
      ((P.map (algebraMap ℚ L)).roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    have h := (Polynomial.IsSplittingField.splits L P).eq_prod_roots
    rwa [hP_monic_L.leadingCoeff, map_one, one_mul] at h
  have hroots_R : ((G.adjMatrix ℝ).charpoly).roots = (P.map (algebraMap ℚ L)).roots.map ι := by
    have hP_prod_R : (G.adjMatrix ℝ).charpoly =
        (((P.map (algebraMap ℚ L)).roots.map ι).map
          fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [← hP_map, ← ι.comp_algebraMap, ← Polynomial.map_map]
      conv_lhs => rw [hP_prod_L, Polynomial.map_multiset_prod, Multiset.map_map]
      rw [Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ by simp)
    rw [hP_prod_R, Polynomial.roots_multiset_prod_X_sub_C]
  have hι_mem_roots : ∀ α ∈ S_L, ι α ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset := fun α hα ↦ by
    rw [Multiset.mem_toFinset, hroots_R, Multiset.mem_map]
    exact ⟨α, Multiset.mem_toFinset.mp hα, rfl⟩
  have hι_support_iff : ∀ α ∈ S_L, ι α ∈ G.eigenvalueSupport u ↔
      (Polynomial.aeval (G.adjMatrix L) (lagrangePoly S_L α)) u u ≠ 0 := by
    intro α hα
    let qα : Polynomial ℝ := (lagrangePoly S_L α).map ι.toRingHom
    have hsum : Polynomial.aeval (G.adjMatrix ℝ) qα = G.spectralProj (ι α) := by
      rw [G.aeval_eq_sum_eval_smul_spectralProj]
      refine (Finset.sum_eq_single (ι α) ?_ (fun h ↦ absurd (hι_mem_roots α hα) h)).trans ?_
      · intro θ hθ hne
        rw [Multiset.mem_toFinset, hroots_R, Multiset.mem_map] at hθ
        obtain ⟨γ, hγ, rfl⟩ := hθ
        have hev : qα.eval (ι γ) = 0 := by
          change Polynomial.eval (ι.toRingHom γ) ((lagrangePoly S_L α).map ι.toRingHom) = 0
          rw [Polynomial.eval_map, Polynomial.eval₂_hom, lagrangePoly_eval_ne S_L α γ
            (Multiset.mem_toFinset.mpr hγ) (fun heq ↦ hne (congrArg ι heq)), map_zero]
        rw [hev, zero_smul]
      · have hev : qα.eval (ι α) = 1 := by
          change Polynomial.eval (ι.toRingHom α) ((lagrangePoly S_L α).map ι.toRingHom) = 1
          rw [Polynomial.eval_map, Polynomial.eval₂_hom, lagrangePoly_eval_self, map_one]
        rw [hev, one_smul]
    have haeval_eq : (G.spectralProj (ι α)) u u =
        ι ((Polynomial.aeval (G.adjMatrix L) (lagrangePoly S_L α)) u u) := by
      have hm := congrArg (fun M : Matrix V V ℝ ↦ M u u)
        (hsum.symm.trans (aeval_adjMatrix_map G ι.toRingHom (lagrangePoly S_L α)))
      simpa [qα] using hm
    rw [G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero, haeval_eq]
    exact map_ne_zero_iff ι ι.injective
  have hθ₀_roots := G.eigenvalueSupport_subset_roots u hθ₀_supp
  rw [Multiset.mem_toFinset, hroots_R, Multiset.mem_map] at hθ₀_roots
  obtain ⟨α₀, hα₀_roots, hα₀_eq⟩ := hθ₀_roots
  have hα₀_mem : α₀ ∈ S_L := Multiset.mem_toFinset.mpr hα₀_roots
  have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ hθ₀_ne (by rw [← hα₀_eq, h0, map_zero])
  have hα₀_aeval : (Polynomial.aeval (G.adjMatrix L) (lagrangePoly S_L α₀)) u u ≠ 0 :=
    (hι_support_iff α₀ hα₀_mem).mp (hα₀_eq ▸ hθ₀_supp)
  have hgal_fixed : ∀ σ : L ≃ₐ[ℚ] L, σ (α₀ ^ 2) = α₀ ^ 2 := by
    intro σ
    have hS_inv : ∀ β ∈ S_L, σ β ∈ S_L := by
      intro β hβ; dsimp only [S_L] at hβ ⊢
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0_L, Polynomial.IsRoot.def,
        Polynomial.eval_map]
      have hroot := (Polynomial.mem_roots hP_ne0_L).mp (Multiset.mem_toFinset.mp hβ)
      rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hroot
      have hhom := Polynomial.hom_eval₂ P (algebraMap ℚ L) σ.toRingHom β
      have hcomp : σ.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ L := by ext q; simp
      rw [hcomp, hroot, map_zero] at hhom
      exact hhom.symm
    have hσα₀_aeval : (Polynomial.aeval (G.adjMatrix L) (lagrangePoly S_L (σ α₀))) u u ≠ 0 := by
      have hm := congrArg (fun M : Matrix V V L ↦ M u u)
        ((aeval_adjMatrix_map G σ.toRingHom (lagrangePoly S_L α₀)).symm.trans
          (by rw [lagrangePoly_map_algEquiv S_L σ hS_inv α₀]))
      have hm' : σ ((Polynomial.aeval (G.adjMatrix L) (lagrangePoly S_L α₀)) u u) =
          (Polynomial.aeval (G.adjMatrix L) (lagrangePoly S_L (σ α₀))) u u := by simpa using hm
      exact hm' ▸ (map_ne_zero_iff σ σ.injective).mpr hα₀_aeval
    obtain ⟨qσ, hqσ⟩ := hq (ι (σ α₀)) ((hι_support_iff (σ α₀) (hS_inv α₀ hα₀_mem)).mpr hσα₀_aeval)
    have hσ_eq : σ α₀ = algebraMap ℚ L qσ * α₀ := ι.injective (by
      simpa [Algebra.algebraMap_eq_smul_one, Rat.smul_def, ← hα₀_eq] using hqσ)
    have hpow_eq : ∀ k : ℕ, (σ ^ k) α₀ = algebraMap ℚ L (qσ ^ k) * α₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, σ.commutes, hσ_eq, pow_succ',
          map_mul, map_pow]
        ring
    let N : ℕ := orderOf σ
    have hN_pow : (σ ^ N) α₀ = α₀ := by rw [pow_orderOf_eq_one]; rfl
    have hqN : algebraMap ℚ L (qσ ^ N) * α₀ = 1 * α₀ := by rw [← hpow_eq N, hN_pow, one_mul]
    have hq2_one : qσ ^ 2 = 1 := rat_pow_eq_one_imp_sq_eq_one (orderOf_pos σ)
      ((algebraMap ℚ L).injective (by simpa using mul_right_cancel₀ hα₀_ne hqN))
    rw [map_pow, hσ_eq, mul_pow, ← map_pow, hq2_one, map_one, one_mul]
  have hgal : IsGalois ℚ L := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨q₀, hq₀⟩ := IntermediateField.mem_bot.mp
    ((IsGalois.mem_bot_iff_fixed (α₀ ^ 2)).mpr hgal_fixed)
  have hθ₀_sq : θ₀ ^ 2 = (q₀ : ℝ) := by
    have h1 := congrArg ι hq₀; rw [map_pow, hα₀_eq, ι.commutes] at h1; simpa using h1.symm
  have hq₀_int : IsIntegral ℤ q₀ := by
    have hsq_int : IsIntegral ℤ (θ₀ ^ 2) :=
      (isIntegral_int_of_mem_charpoly_roots G (G.eigenvalueSupport_subset_roots u hθ₀_supp)).pow 2
    rw [hθ₀_sq] at hsq_int
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℝ)
      (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp hsq_int
  obtain ⟨m₀_int, hm₀_int⟩ := int_of_isIntegral_rat hq₀_int
  have hm₀_pos_int : 0 < m₀_int := by
    have hsq_pos : 0 < θ₀ ^ 2 := sq_pos_of_ne_zero hθ₀_ne
    rw [hθ₀_sq, ← hm₀_int] at hsq_pos; exact_mod_cast hsq_pos
  obtain ⟨m₀, hm₀⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hm₀_pos_int)
  obtain ⟨c, Δ, hc_pos, hΔ, hm₀_fac⟩ := exists_squarefree_nat_mul_sq m₀ (by omega)
  let b₀ : ℤ := if 0 ≤ θ₀ then (c : ℤ) else -(c : ℤ)
  have hb₀_ne : b₀ ≠ 0 := by dsimp [b₀]; split_ifs <;> omega
  have hb₀_sq : (b₀ : ℝ) ^ 2 = (c : ℝ) ^ 2 := by dsimp [b₀]; split_ifs <;> simp
  have hθ₀_sq_fac : θ₀ ^ 2 = ((b₀ : ℝ) * Real.sqrt Δ) ^ 2 := by
    rw [hθ₀_sq, ← hm₀_int, hm₀, hm₀_fac]; push_cast
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ), hb₀_sq]
  have hθ₀_eq : θ₀ = (b₀ : ℝ) * Real.sqrt Δ := by
    have hΔ_pos : 0 < (Δ : ℝ) := by rcases hΔ with rfl | ⟨h1, _⟩ <;> positivity
    have hpos_prod : 0 < (c : ℝ) * Real.sqrt Δ := by positivity
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hθ₀_sq_fac with heq | hneg
    · exact heq
    · by_cases hpos : 0 ≤ θ₀
      · have hb₀_eq : b₀ = (c : ℤ) := ite_eq_left_iff.mpr fun h ↦ absurd hpos h
        dsimp [b₀] at hneg
        have hneg' : θ₀ = -((c : ℝ) * Real.sqrt Δ) := by
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)] at hneg
          simpa using hneg
        rw [hb₀_eq]; push_cast; linarith
      · have hb₀_eq : b₀ = -(c : ℤ) := ite_eq_right_iff.mpr fun h ↦ absurd h hpos
        dsimp [b₀] at hneg
        have hneg' : θ₀ = (c : ℝ) * Real.sqrt Δ := by
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos)] at hneg
          push_cast at hneg; linarith
        rw [hb₀_eq]; push_cast; linarith
  refine ⟨Δ, hΔ, b₀, hb₀_ne, hθ₀_eq, fun θ hθ_supp q hq_eq ↦ ?_⟩
  have hθ_int := isIntegral_int_of_mem_charpoly_roots G (G.eigenvalueSupport_subset_roots u hθ_supp)
  have hθ_eq' : θ = ((q * (b₀ : ℚ) : ℚ) : ℝ) * Real.sqrt Δ := by
    rw [hq_eq, hθ₀_eq]; push_cast; ring
  obtain ⟨b, hb⟩ := int_of_rat_sq_mul_squarefree_isIntegral hΔ (hθ_eq' ▸ hθ_int)
  exact ⟨b, hb, by rw [hθ_eq', ← hb]; push_cast; rfl⟩

/-- **Theorem 4, phase restriction**: For `u` with `0 ∉ G.eigenvalueSupport u`,
`blowUp 2 G` exhibits PST between `(0, u)` and `(1, u)` iff it exhibits PST between `(0, u)` and
`(1, u)` with phase factor `-1`. -/
theorem hasPerfectStateTransfer_blowUp_two_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V} (h0 : (0 : ℝ) ∉ G.eigenvalueSupport u) :
    (blowUp 2 G).HasPerfectStateTransfer (0, u) (1, u) ↔
      ∃ τ : ℝ, (blowUp 2 G).HasPerfectStateTransferAt (0, u) (1, u) τ ∧
        (blowUp 2 G).quantumWalk τ *ᵥ Pi.single (0, u) 1 = (-1 : ℂ) • Pi.single (1, u) 1 := by
  rw [hasPerfectStateTransfer_def]
  constructor
  · rintro ⟨τ, hpst⟩
    obtain ⟨hne, _, γ, hγ_norm, hwalk⟩ :=
      ((blowUp 2 G).hasPerfectStateTransferAt_def (0, u) (1, u) τ).mp hpst
    have hdiag_val : (blowUp 2 G).quantumWalk τ (0, u) (1, u) = γ :=
      (((blowUp 2 G).quantumWalk_mulVec_single_eq_smul_iff τ (0, u) (1, u) γ).mp hwalk).1
    have hpgst : (blowUp 2 G).HasPGSTWith (0, u) (1, u) γ (fun _ ↦ τ) :=
      ((blowUp 2 G).hasPGSTWith_def (0, u) (1, u) γ (fun _ ↦ τ)).mpr
        ⟨hne, hγ_norm, by simp [hdiag_val]⟩
    have hneg0 : (blowUp 2 G).spectralProj 0 (0, u) (1, u) =
        -(blowUp 2 G).spectralProj 0 (0, u) (0, u) := by
      have hp0 := spectralProj_blowUp_zero (n := 2) G
      have h01 : ((0, u) : ZMod 2 × V) ≠ (1, u) := fun h ↦ by cases h
      have hdiag : G.spectralProj 0 u u = 0 :=
        not_not.mp ((G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u 0).not.mp h0)
      simp only [hp0, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne h01,
        Matrix.smul_apply, Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul, smul_eq_mul,
        hdiag]
      norm_num
    have hmem0 : (0 : ℝ) ∈ (blowUp 2 G).eigenvalueSupport (0, u) := by
      rw [eigenvalueSupport_blowUp (le_rfl : 2 ≤ 2) G 0 u]; exact Finset.mem_insert_self 0 _
    have hlim := hpgst.tendsto_exp_of_spectralProj_apply_eq_neg hmem0 hneg0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hlim
    have hγ : γ = -1 := neg_eq_iff_eq_neg.mp (tendsto_nhds_unique tendsto_const_nhds hlim).symm
    exact ⟨τ, hpst, hγ ▸ hwalk⟩
  · exact fun ⟨τ, hpst, _⟩ ↦ ⟨τ, hpst⟩

/-- **Theorem 4**: Four-way equivalence characterizing PST between `(0, u)` and
`(1, u)` in `blowUp 2 G` when `0 ∉ G.eigenvalueSupport u`. -/
theorem hasPerfectStateTransfer_blowUp_two_tfae {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V} (h0 : (0 : ℝ) ∉ G.eigenvalueSupport u) :
    [ ∃ τ : ℝ, (blowUp 2 G).HasPerfectStateTransferAt (0, u) (1, u) τ ∧
        (blowUp 2 G).quantumWalk τ *ᵥ Pi.single (0, u) 1 = (-1 : ℂ) • Pi.single (1, u) 1,
      ∃ τ : ℝ, ∀ θ ∈ G.eigenvalueSupport u,
        Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ : ℂ)) = -1,
      ∃ τ : ℝ, 0 < τ ∧ G.quantumWalk τ *ᵥ Pi.single u 1 = (-1 : ℂ) • Pi.single u 1,
      ∃ (Δ : ℕ) (v : ℕ), (Δ = 1 ∨ (1 < Δ ∧ Squarefree Δ)) ∧
        ∀ θ ∈ G.eigenvalueSupport u,
          ∃ b : ℤ, θ = (b : ℝ) * Real.sqrt Δ ∧ padicValInt 2 b = v ].TFAE := by
  have hpos_of_exp : ∀ {τ : ℝ},
      (∀ θ ∈ G.eigenvalueSupport u, Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ : ℂ)) = -1) →
      0 < |τ| ∧ ∀ θ ∈ G.eigenvalueSupport u,
        Complex.exp (Complex.I * ((|τ| : ℝ) : ℂ) * (2 * (θ : ℂ))) = -1 ∧
        Complex.exp (Complex.I * ((2 * |τ| : ℝ) : ℂ) * (θ : ℂ)) = -1 := by
    intro τ hexp
    obtain ⟨θ₀, hθ₀⟩ := G.eigenvalueSupport_nonempty u
    have hτ_ne : τ ≠ 0 := fun h0τ ↦ by
      have hbad := hexp θ₀ hθ₀; simp [h0τ] at hbad; norm_num at hbad
    refine ⟨abs_pos.mpr hτ_ne, fun θ hθ ↦ ?_⟩
    have h1 := hexp θ hθ
    rcases abs_choice τ with hpos | hneg
    · have hinv1 := congrArg Inv.inv h1
      rw [← Complex.exp_neg, inv_neg, inv_one] at hinv1
      have hinv2 := hinv1
      have heq1 : -(-2 * Complex.I * (θ : ℂ) * (τ : ℂ)) =
          Complex.I * ((|τ| : ℝ) : ℂ) * (2 * (θ : ℂ)) := by rw [hpos]; ring
      have heq2 : -(-2 * Complex.I * (θ : ℂ) * (τ : ℂ)) =
          Complex.I * ((2 * |τ| : ℝ) : ℂ) * (θ : ℂ) := by rw [hpos]; push_cast; ring
      rw [heq1] at hinv1; rw [heq2] at hinv2
      exact ⟨hinv1, hinv2⟩
    · have heq1 : Complex.I * ((|τ| : ℝ) : ℂ) * (2 * (θ : ℂ)) =
          -2 * Complex.I * (θ : ℂ) * (τ : ℂ) := by rw [hneg]; push_cast; ring
      have heq2 : Complex.I * ((2 * |τ| : ℝ) : ℂ) * (θ : ℂ) =
          -2 * Complex.I * (θ : ℂ) * (τ : ℂ) := by rw [hneg]; push_cast; ring
      exact ⟨heq1 ▸ h1, heq2 ▸ h1⟩
  have h12 :
      (∃ τ : ℝ, (blowUp 2 G).HasPerfectStateTransferAt (0, u) (1, u) τ ∧
        (blowUp 2 G).quantumWalk τ *ᵥ Pi.single (0, u) 1 = (-1 : ℂ) • Pi.single (1, u) 1) →
      (∃ τ : ℝ, ∀ θ ∈ G.eigenvalueSupport u,
        Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ : ℂ)) = -1) := by
    rintro ⟨τ, _, hwalk⟩
    have hdiag_val := (((blowUp 2 G).quantumWalk_mulVec_single_eq_smul_iff τ (0, u) (1, u)
      (-1)).mp hwalk).1
    have hpgst : (blowUp 2 G).HasPGSTWith (0, u) (1, u) (-1) (fun _ ↦ τ) :=
      ((blowUp 2 G).hasPGSTWith_def (0, u) (1, u) (-1) (fun _ ↦ τ)).mpr
        ⟨(fun h ↦ by cases h), by simp, by simp [hdiag_val]⟩
    refine ⟨τ, fun θ hθ ↦ ?_⟩
    have hmem2 : ((2 : ℕ) : ℝ) * θ ∈ (blowUp 2 G).eigenvalueSupport (0, u) := by
      rw [eigenvalueSupport_blowUp (le_rfl : 2 ≤ 2) G 0 u]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hθ)
    have heq_proj : (blowUp 2 G).spectralProj (((2 : ℕ) : ℝ) * θ) (0, u) (1, u) =
        (blowUp 2 G).spectralProj (((2 : ℕ) : ℝ) * θ) (0, u) (0, u) := by
      rw [spectralProj_blowUp_mul_of_ne_zero (n := 2) G (fun h ↦ h0 (h ▸ hθ))]; simp
    have heq_const : Complex.exp (Complex.I * (τ : ℂ) * ((((2 : ℕ) : ℝ) * θ : ℝ) : ℂ)) = -1 :=
      tendsto_nhds_unique tendsto_const_nhds
        (hpgst.tendsto_exp_of_spectralProj_apply_eq hmem2 heq_proj)
    have hconj := congrArg star heq_const
    rw [star_neg, star_one, Complex.star_def, ← Complex.exp_conj] at hconj
    have hexp_arg :
        (starRingEnd ℂ) (Complex.I * (τ : ℂ) * ((((2 : ℕ) : ℝ) * θ : ℝ) : ℂ)) =
          -2 * Complex.I * (θ : ℂ) * (τ : ℂ) := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, Complex.ofReal_mul,
        Complex.ofReal_natCast]
      ring
    rwa [hexp_arg] at hconj
  have h21 :
      (∃ τ : ℝ, ∀ θ ∈ G.eigenvalueSupport u,
        Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ : ℂ)) = -1) →
      (∃ τ : ℝ, (blowUp 2 G).HasPerfectStateTransferAt (0, u) (1, u) τ ∧
        (blowUp 2 G).quantumWalk τ *ᵥ Pi.single (0, u) 1 = (-1 : ℂ) • Pi.single (1, u) 1) := by
    rintro ⟨τ, hexp⟩
    obtain ⟨hσ_pos, hσ_exp⟩ := hpos_of_exp hexp
    let σ : ℝ := |τ|
    have hwalk_entry : (blowUp 2 G).quantumWalk σ (0, u) (1, u) = -1 := by
      rw [quantumWalk_blowUp_apply_of_ne (le_rfl : 2 ≤ 2) G σ (by decide : (0 : ZMod 2) ≠ 1) u]
      have hcongr : ∑ θ ∈ G.eigenvalueSupport u,
          (Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * (θ : ℂ) * (σ : ℂ)) - 1) *
            (G.spectralProj θ u u : ℂ) =
          ∑ θ ∈ G.eigenvalueSupport u, (-2 : ℂ) * (G.spectralProj θ u u : ℂ) :=
        Finset.sum_congr rfl fun θ hθ ↦ by
          rw [Nat.cast_ofNat, show Complex.I * (2 : ℂ) * (θ : ℂ) * (σ : ℂ) =
            Complex.I * (σ : ℂ) * (2 * (θ : ℂ)) by ring, (hσ_exp θ hθ).1]; ring
      have hdiag_sum : ∑ θ ∈ G.eigenvalueSupport u, (G.spectralProj θ u u : ℂ) = 1 := by
        exact_mod_cast G.sum_spectralProj_eigenvalueSupport_diag u
      rw [hcongr, ← Finset.mul_sum, hdiag_sum, mul_one]; norm_num
    have hwalk := ((blowUp 2 G).quantumWalk_mulVec_single_eq_smul_iff σ (0, u) (1, u) (-1)).mpr
      ⟨hwalk_entry, by simp⟩
    exact ⟨σ, ((blowUp 2 G).hasPerfectStateTransferAt_def (0, u) (1, u) σ).mpr
      ⟨(fun h ↦ by cases h), hσ_pos, -1, by simp, hwalk⟩, hwalk⟩
  have h23 :
      (∃ τ : ℝ, ∀ θ ∈ G.eigenvalueSupport u,
        Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ : ℂ)) = -1) →
      (∃ τ : ℝ, 0 < τ ∧ G.quantumWalk τ *ᵥ Pi.single u 1 = (-1 : ℂ) • Pi.single u 1) := by
    rintro ⟨τ, hexp⟩
    obtain ⟨hσ_pos, hσ_exp⟩ := hpos_of_exp hexp
    let σ : ℝ := |τ|
    have hwalk_entry : G.quantumWalk (2 * σ) u u = -1 := by
      rw [G.quantumWalk_apply_eq_sum_eigenvalueSupport]
      have hcongr : ∑ θ ∈ G.eigenvalueSupport u,
          Complex.exp (Complex.I * ((2 * σ : ℝ) : ℂ) * (θ : ℂ)) * (G.spectralProj θ u u : ℂ) =
          ∑ θ ∈ G.eigenvalueSupport u, (-1 : ℂ) * (G.spectralProj θ u u : ℂ) :=
        Finset.sum_congr rfl fun θ hθ ↦ by rw [(hσ_exp θ hθ).2]
      have hdiag_sum : ∑ θ ∈ G.eigenvalueSupport u, (G.spectralProj θ u u : ℂ) = 1 := by
        exact_mod_cast G.sum_spectralProj_eigenvalueSupport_diag u
      rw [hcongr, ← Finset.mul_sum, hdiag_sum, mul_one]
    exact ⟨2 * σ, by linarith,
      (G.quantumWalk_mulVec_single_eq_smul_iff (2 * σ) u u (-1)).mpr ⟨hwalk_entry, by simp⟩⟩
  have h32 :
      (∃ τ : ℝ, 0 < τ ∧ G.quantumWalk τ *ᵥ Pi.single u 1 = (-1 : ℂ) • Pi.single u 1) →
      (∃ τ : ℝ, ∀ θ ∈ G.eigenvalueSupport u,
        Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ : ℂ)) = -1) := by
    rintro ⟨τ, _, hwalk⟩
    have hdiag : G.quantumWalk τ u u = -1 :=
      ((G.quantumWalk_mulVec_single_eq_smul_iff τ u u (-1)).mp hwalk).1
    rw [G.quantumWalk_apply_eq_sum_eigenvalueSupport] at hdiag
    have hsum_w : ∑ θ : G.eigenvalueSupport u, G.spectralProj θ.1 u u = 1 := by
      change ∑ θ ∈ (G.eigenvalueSupport u).attach, G.spectralProj θ.1 u u = 1
      rw [Finset.sum_attach (G.eigenvalueSupport u) (fun θ ↦ G.spectralProj θ u u)]
      exact G.sum_spectralProj_eigenvalueSupport_diag u
    have hsum_eq : ∑ θ : G.eigenvalueSupport u,
        Complex.exp (Complex.I * (τ : ℂ) * (θ.1 : ℂ)) * (G.spectralProj θ.1 u u : ℂ) = -1 := by
      change ∑ θ ∈ (G.eigenvalueSupport u).attach,
        Complex.exp (Complex.I * (τ : ℂ) * (θ.1 : ℂ)) * (G.spectralProj θ.1 u u : ℂ) = -1
      rw [Finset.sum_attach (G.eigenvalueSupport u)
        (fun θ ↦ Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) * (G.spectralProj θ u u : ℂ)), hdiag]
    have hphase := eq_of_sum_weighted_eq_phase
      (w := fun θ : G.eigenvalueSupport u ↦ G.spectralProj θ.1 u u)
      (z := fun θ : G.eigenvalueSupport u ↦ Complex.exp (Complex.I * (τ : ℂ) * (θ.1 : ℂ)))
      (fun θ ↦ (G.mem_eigenvalueSupport_iff_spectralProj_diag_pos u θ.1).mp θ.2) hsum_w
      (fun θ ↦ by
        rw [show Complex.I * (τ : ℂ) * (θ.1 : ℂ) = ((τ * θ.1 : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by simp) hsum_eq
    refine ⟨-τ / 2, fun θ hθ ↦ ?_⟩
    rw [show -2 * Complex.I * (θ : ℂ) * ((-τ / 2 : ℝ) : ℂ) =
      Complex.I * (τ : ℂ) * (θ : ℂ) by push_cast; ring]
    exact hphase ⟨θ, hθ⟩
  have h24 :
      (∃ τ : ℝ, ∀ θ ∈ G.eigenvalueSupport u,
        Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ : ℂ)) = -1) →
      (∃ (Δ : ℕ) (v : ℕ), (Δ = 1 ∨ (1 < Δ ∧ Squarefree Δ)) ∧
        ∀ θ ∈ G.eigenvalueSupport u,
          ∃ b : ℤ, θ = (b : ℝ) * Real.sqrt Δ ∧ padicValInt 2 b = v) := by
    rintro ⟨τ, hexp⟩
    have hmul_pi : ∀ θ ∈ G.eigenvalueSupport u,
        ∃ m : ℤ, -2 * θ * τ = ((2 * m + 1 : ℤ) : ℝ) * Real.pi := by
      intro θ hθ
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp
        ((hexp θ hθ).trans Complex.exp_pi_mul_I.symm)
      refine ⟨m, ?_⟩
      have him := congrArg Complex.im hm
      simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.neg_im,
        Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
      push_cast; linarith
    obtain ⟨θ₀, hθ₀⟩ := G.eigenvalueSupport_nonempty u
    have hθ₀_ne : θ₀ ≠ 0 := fun h ↦ h0 (h ▸ hθ₀)
    obtain ⟨m₀, hm₀⟩ := hmul_pi θ₀ hθ₀
    have hm₀_odd_ne : (2 * m₀ + 1 : ℤ) ≠ 0 := by omega
    have hτ_ne : τ ≠ 0 := fun h0τ ↦ by
      rw [h0τ, mul_zero] at hm₀
      exact mul_ne_zero (Int.cast_ne_zero.mpr hm₀_odd_ne) Real.pi_ne_zero hm₀.symm
    have hrat_mul : ∀ θ ∈ G.eigenvalueSupport u, ∃ m : ℤ,
        θ = ((((2 * m + 1 : ℤ) : ℚ) / ((2 * m₀ + 1 : ℤ) : ℚ) : ℚ) : ℝ) * θ₀ := by
      intro θ hθ
      obtain ⟨m, hm⟩ := hmul_pi θ hθ
      refine ⟨m, ?_⟩
      have h1 : (-2 * τ) * (θ * ((2 * m₀ + 1 : ℤ) : ℝ)) =
          (-2 * τ) * (θ₀ * ((2 * m + 1 : ℤ) : ℝ)) := by
        calc (-2 * τ) * (θ * ((2 * m₀ + 1 : ℤ) : ℝ))
            = (-2 * θ * τ) * ((2 * m₀ + 1 : ℤ) : ℝ) := by ring
          _ = (-2 * θ₀ * τ) * ((2 * m + 1 : ℤ) : ℝ) := by rw [hm, hm₀]; ring
          _ = (-2 * τ) * (θ₀ * ((2 * m + 1 : ℤ) : ℝ)) := by ring
      have h3 := mul_left_cancel₀ (mul_ne_zero (by norm_num) hτ_ne) h1
      have h4 : (2 * (m₀ : ℝ) + 1) ≠ 0 := by exact_mod_cast hm₀_odd_ne
      push_cast at h3 ⊢
      rw [div_mul_eq_mul_div, eq_div_iff h4]
      linarith
    obtain ⟨Δ, hΔ, b₀, hb₀_ne, _, hgal⟩ :=
      exists_squarefree_sqrt_of_eigenvalueSupport_rat_mul G hθ₀ hθ₀_ne
        (fun θ hθ ↦ let ⟨m, hm⟩ := hrat_mul θ hθ; ⟨_, hm⟩)
    refine ⟨Δ, padicValInt 2 b₀, hΔ, fun θ hθ ↦ ?_⟩
    obtain ⟨m, hm⟩ := hrat_mul θ hθ
    obtain ⟨b, hb_rat, hb_eq⟩ := hgal θ hθ _ hm
    refine ⟨b, hb_eq, ?_⟩
    have hb_ne : b ≠ 0 := fun hb0 ↦ by rw [hb_eq, hb0, Int.cast_zero, zero_mul] at hθ; exact h0 hθ
    have hm₀_odd_ne_Q : ((2 * m₀ + 1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm₀_odd_ne
    have hrel_Z : b * (2 * m₀ + 1) = b₀ * (2 * m + 1) := by
      exact_mod_cast (by rw [hb_rat]; field_simp :
        (b : ℚ) * ((2 * m₀ + 1 : ℤ) : ℚ) = (b₀ : ℚ) * ((2 * m + 1 : ℤ) : ℚ))
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hpadic := congrArg (padicValInt 2) hrel_Z
    rw [padicValInt.mul hb_ne hm₀_odd_ne, padicValInt.mul hb₀_ne (by omega)] at hpadic
    have hodd_val (k : ℤ) : padicValInt 2 (2 * k + 1) = 0 := by
      by_contra hne
      have hdvd2 : (2 : ℤ) ^ 1 ∣ 2 * k + 1 :=
        (padicValInt_dvd_iff 1 (2 * k + 1)).mpr (Or.inr (Nat.pos_of_ne_zero hne))
      rw [pow_one] at hdvd2; omega
    simpa [hodd_val m₀, hodd_val m] using hpadic
  have h42 :
      (∃ (Δ : ℕ) (v : ℕ), (Δ = 1 ∨ (1 < Δ ∧ Squarefree Δ)) ∧
        ∀ θ ∈ G.eigenvalueSupport u,
          ∃ b : ℤ, θ = (b : ℝ) * Real.sqrt Δ ∧ padicValInt 2 b = v) →
      (∃ τ : ℝ, ∀ θ ∈ G.eigenvalueSupport u,
        Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ : ℂ)) = -1) := by
    rintro ⟨Δ, v, hΔ, hθ_rep⟩
    have hΔ_pos : 0 < (Δ : ℝ) := by rcases hΔ with rfl | ⟨h1, _⟩ <;> positivity
    have hsqrt_ne : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ_pos).ne'
    refine ⟨Real.pi / ((2 : ℝ) ^ (v + 1) * Real.sqrt Δ), fun θ hθ ↦ ?_⟩
    obtain ⟨b, hb_eq, hbv⟩ := hθ_rep θ hθ
    have hb_ne : b ≠ 0 := fun hb0 ↦ by rw [hb_eq, hb0, Int.cast_zero, zero_mul] at hθ; exact h0 hθ
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨c, hc⟩ := hbv ▸ padicValInt_dvd b
    have hnot_dvd2 : ¬ (2 : ℤ) ∣ c := fun hc2 ↦ by
      have hdvd_succ : (2 : ℤ) ^ (v + 1) ∣ b := by rw [hc, pow_succ]; exact mul_dvd_mul_left _ hc2
      rcases (padicValInt_dvd_iff (v + 1) b).mp hdvd_succ with h0' | hle
      · exact hb_ne h0'
      · rw [hbv] at hle; omega
    obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp fun hev ↦ hnot_dvd2 (even_iff_two_dvd.mp hev)
    have harg : -2 * θ * (Real.pi / ((2 : ℝ) ^ (v + 1) * Real.sqrt Δ)) =
        -((2 * k + 1 : ℤ) : ℝ) * Real.pi := by
      rw [hb_eq, hc, hk]; push_cast; rw [pow_succ]; field_simp [hsqrt_ne]
    have hexp_eq : -2 * Complex.I * (θ : ℂ) *
        ((Real.pi / ((2 : ℝ) ^ (v + 1) * Real.sqrt Δ) : ℝ) : ℂ) =
        (-(2 * k + 1 : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      have h1 := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) harg
      push_cast at h1 ⊢; linear_combination h1
    rw [hexp_eq, show ((-(2 * k + 1 : ℤ) : ℂ) * (Real.pi * Complex.I)) =
      ((-k - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.exp_pi_mul_I]
  tfae_have 1 → 2 := h12
  tfae_have 2 → 1 := h21
  tfae_have 2 → 3 := h23
  tfae_have 3 → 2 := h32
  tfae_have 2 → 4 := h24
  tfae_have 4 → 2 := h42
  tfae_finish

end PGSTAndPST

end Papers.arxiv_2308_13887
