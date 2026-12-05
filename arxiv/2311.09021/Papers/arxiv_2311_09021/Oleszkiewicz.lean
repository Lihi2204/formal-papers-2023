module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Eskenazis, Haonan Zhang,
   "Approximation of polynomials from Walsh tail spaces", arXiv:2311.09021,
   https://arxiv.org/abs/2311.09021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09021.DualityAndHitczenko

import PaperLib.Analysis.Approximation.Jackson.Direct
import PaperLib.Analysis.BooleanFunction.FigielProjection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.Normed.Module.Annihilator

/-!
# Oleszkiewicz's Inequality and Its Dual $L^\infty$ Formulation

Formalization (under standard Lean axioms) of Oleszkiewicz's $L^1$-distance inequality for
Rademacher sums from Walsh
tail spaces (`eq:ole`, `eq:ole0`) and its dual $L^\infty$ formulation (`Remark 3`) from
Eskenazis–Zhang (`arXiv:2311.09021`, *Approximation of polynomials from Walsh tail spaces*):

1. **Jackson–Chebyshev polynomial sign approximation (`exists_ole_poly`)**: via
   `AddCircle.circleJacksonMean` on `AddCircle (2 * π)` and `Polynomial.Chebyshev.T_real_cos`, we
   construct a real polynomial $Q$ of degree $\le k$ with $|Q(t)| \le 1$ and
   $|t| / 2 - 64 / k \le t Q(t)$ for all $t \in [-1, 1]$.
2. **Oleszkiewicz's inequality (`eq:ole`, `eq:ole0`)**: lower bound via truncation + `Q` + Szarek–
   Latała–Oleszkiewicz $L^1$–$L^2$ Khintchine inequality; upper bound via Figiel's level-$1$
   Rademacher projection bound and `TauCeti.abs_dotProduct_le_seqKFunctional_mul_max`.
3. **Dual Oleszkiewicz equivalence (`Remark 3`)**: via `Submodule.exists_dual_eq_infDist`,
   Oleszkiewicz's inequality, and `TauCeti.sSup_abs_dotProduct_seqKFunctional_eq_max`.
4. **Active joint non-vacuity witnesses** on `Fin 4 → Bool` and `Fin 3 → Bool`.

## Main declarations

- `BooleanFunction.WalshTail.tailInfDist_rademacherLin_le_seqKFunctional`,
  `BooleanFunction.WalshTail.oleszkiewicz_seqKFunctional_equiv`,
  `BooleanFunction.WalshTail.oleszkiewicz_tailInfDist_equiv`,
  `BooleanFunction.WalshTail.oleszkiewicz_rademacherSum_equiv`,
  `BooleanFunction.WalshTail.oleszkiewicz_dual_equiv`.
- `BooleanFunction.WalshTail.oleszkiewicz_fin_four_witness`,
  `BooleanFunction.WalshTail.oleszkiewicz_dual_fin_three_witness`.

## Source correspondence

- `main.tex`:
  - , lines 167–170: `oleszkiewicz_rademacherSum_equiv`.
  - , lines 173–176: `oleszkiewicz_tailInfDist_equiv`,
    `oleszkiewicz_seqKFunctional_equiv`, `tailInfDist_rademacherLin_le_seqKFunctional`.
  - `Remark 3`, lines 404–410: `oleszkiewicz_dual_equiv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace BooleanFunction.WalshTail

open MeasureTheory
open CommunicationComplexity (boolSign boolSign_false boolSign_true
  boolSign_eq_one_or_neg_one)
open scoped BigOperators BooleanFunction ENNReal Polynomial

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Local Helpers -/

section Helpers

private lemma norm_eq_of_fintype {ι : Type*} (inst₁ inst₂ : Fintype Ω[ι]) (f : Ω[ι] → ℝ) :
    @norm (Ω[ι] → ℝ) (@SeminormedAddCommGroup.toNorm _ (@Pi.seminormedAddCommGroup _ _ inst₁ _)) f =
      @norm (Ω[ι] → ℝ) (@SeminormedAddCommGroup.toNorm _ (@Pi.seminormedAddCommGroup _ _ inst₂ _))
        f := by
  obtain rfl := Subsingleton.elim inst₁ inst₂
  rfl

private lemma expect_eq_of_fintype {α : Type*} (inst₁ inst₂ : Fintype α) (f : α → ℝ) :
    @Finset.expect α ℝ _ _ (@Finset.univ α inst₁) f =
      @Finset.expect α ℝ _ _ (@Finset.univ α inst₂) f := by
  obtain rfl := Subsingleton.elim inst₁ inst₂
  rfl

private lemma cubeInner_sub_walshTail {n k : ℕ} {f g h : Ω[Fin n] → ℝ}
    (hg : g ∈ walshTailSubspace n k) (hh : h ∈ walshLowSubspace n k) :
    cubeInner f h = cubeInner (f - g) h := by
  change cubeInner f h = cubeInner (fun x ↦ f x - g x) h
  rw [cubeInner_sub_left,
    cubeInner_eq_zero_of_mem_walshTailSubspace_of_mem_walshLowSubspace hg hh, sub_zero]

private lemma hasFourierDegreeLE_rademacherLin {n : ℕ} (a : Fin n → ℝ) :
    HasFourierDegreeLE 1 (fun x : Ω[Fin n] ↦ ∑ i : Fin n, a i * σ (x i)) := by
  have hsum : (fun x : Ω[Fin n] ↦ ∑ i : Fin n, a i * σ (x i)) =
      fun x ↦ ∑ i : Fin n, (fun y ↦ a i * walshChar {i} y) x := by
    ext x; simp [walshChar_singleton]
  rw [hsum]
  intro S hS
  rw [fourierCoeff_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hdeg : HasFourierDegreeLE 1 (fun y : Ω[Fin n] ↦ a i * walshChar {i} y) :=
    (hasFourierDegreeLE_walshChar (by simp)).smul (a i)
  exact hdeg S hS

private lemma fourierCoeff_rademacherLin_singleton {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    fourierCoeff (fun x : Ω[Fin n] ↦ ∑ j : Fin n, a j * σ (x j)) {i} = a i := by
  have hsum : (fun x : Ω[Fin n] ↦ ∑ j : Fin n, a j * σ (x j)) =
      fun x ↦ ∑ j : Fin n, (fun y ↦ a j * walshChar {j} y) x := by
    ext x; simp [walshChar_singleton]
  rw [hsum, fourierCoeff_sum]
  simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
  rw [Finset.sum_eq_single i
    (fun j _ hji ↦ by
      simp [show ({j} : Finset (Fin n)) ≠ {i} from fun h ↦ hji (Finset.singleton_injective h)])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

private lemma fourierCoeff_rademacherLin_of_card_ne_one {n : ℕ} (a : Fin n → ℝ)
    {S : Finset (Fin n)} (hS : S.card ≠ 1) :
    fourierCoeff (fun x : Ω[Fin n] ↦ ∑ j : Fin n, a j * σ (x j)) S = 0 := by
  have hsum : (fun x : Ω[Fin n] ↦ ∑ j : Fin n, a j * σ (x j)) =
      fun x ↦ ∑ j : Fin n, (fun y ↦ a j * walshChar {j} y) x := by
    ext x; simp [walshChar_singleton]
  rw [hsum, fourierCoeff_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [fourierCoeff_smul, fourierCoeff_walshChar]
  have hne : ({j} : Finset (Fin n)) ≠ S := fun h ↦ hS (h ▸ Finset.card_singleton j)
  simp [hne]

private lemma cubeInner_rademacherLin {n : ℕ} (a : Fin n → ℝ) (h : Ω[Fin n] → ℝ) :
    cubeInner (fun x : Ω[Fin n] ↦ ∑ i : Fin n, a i * σ (x i)) h =
      ∑ i : Fin n, a i * fourierCoeff h {i} := by
  classical
  rw [plancherel]
  have hsub : (Finset.univ.map ⟨fun i : Fin n ↦ ({i} : Finset (Fin n)),
      Finset.singleton_injective⟩) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [fourierCoeff_rademacherLin_singleton]
  · intro S _ hnot
    have hcard : S.card ≠ 1 := by
      intro h1
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      exact hnot (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    rw [fourierCoeff_rademacherLin_of_card_ne_one a hcard, zero_mul]

private def boolToUnits : Bool ≃ ℤˣ where
  toFun b := if b then -1 else 1
  invFun u := if u = 1 then false else true
  left_inv b := by cases b <;> decide
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma boolToUnits_coe_real (b : Bool) : ((boolToUnits b : ℤ) : ℝ) = σ b := by
  cases b <;> simp [boolToUnits, boolSign_false, boolSign_true]

private lemma cubeExpect_abs_rademacher_eq_rademacherMoment_one {n : ℕ} (a : Fin n → ℝ) :
    cubeExpect (fun x : Ω[Fin n] ↦ |∑ i : Fin n, a i * σ (x i)|) =
      TauCeti.rademacherMomentKhintchine 1 a := by
  rw [TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one, cubeExpect_eq_expect,
    expect_eq_of_fintype instFintypeBoolCube Pi.instFintype]
  let e : Ω[Fin n] ≃ (Fin n → ℤˣ) :=
    { toFun := fun x i ↦ boolToUnits (x i)
      invFun := fun ε i ↦ boolToUnits.symm (ε i)
      left_inv := fun x ↦ funext fun i ↦ boolToUnits.left_inv (x i)
      right_inv := fun ε ↦ funext fun i ↦ boolToUnits.right_inv (ε i) }
  refine Fintype.expect_equiv e
    (fun x ↦ |∑ i : Fin n, a i * σ (x i)|)
    (fun ε ↦ ‖∑ i : Fin n, ε i • a i‖ ^ (1 : ℝ)) fun x ↦ ?_
  rw [Real.rpow_one, Real.norm_eq_abs]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [e]
  rw [Units.smul_def, zsmul_eq_mul, boolToUnits_coe_real, mul_comm]

end Helpers

/-! ### 1. Jackson–Chebyshev Polynomial Sign Approximation -/

section JacksonSignPoly

private lemma abs_max_sub_max_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  rcases le_total a x with hax | hxa <;> rcases le_total a y with hay | hya
  · rw [max_eq_right hax, max_eq_right hay]
  · rw [max_eq_right hax, max_eq_left hya, abs_of_nonneg (sub_nonneg.mpr hax)]
    exact (sub_le_sub_left hya x).trans (le_abs_self _)
  · rw [max_eq_left hxa, max_eq_right hay, abs_of_nonpos (sub_nonpos.mpr hay)]
    rw [neg_sub]
    exact (sub_le_sub_left hxa y).trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
  · rw [max_eq_left hxa, max_eq_left hya, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_min_sub_min_le (a x y : ℝ) : |min a x - min a y| ≤ |x - y| := by
  have hneg (u v : ℝ) : min u v = -max (-u) (-v) := by
    rcases le_total u v with h | h <;> simp [h]
  rw [hneg a x, hneg a y, neg_sub_neg, abs_sub_comm]
  exact (abs_max_sub_max_le (-a) (-x) (-y)).trans_eq (by rw [neg_sub_neg, abs_sub_comm])

private lemma signClip_props {M : ℝ} (hM : 0 < M) :
    let φ : ℝ → ℝ := fun t ↦ max (-1 : ℝ) (min 1 (M * t))
    (∀ t : ℝ, |φ t| ≤ 1) ∧
      (∀ t₁ t₂ : ℝ, |φ t₁ - φ t₂| ≤ M * |t₁ - t₂|) ∧
      (∀ t : ℝ, |t| - 1 / M ≤ t * φ t) := by
  intro φ
  refine ⟨fun t ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
    fun t₁ t₂ ↦ ?_, fun t ↦ ?_⟩
  · calc |max (-1 : ℝ) (min 1 (M * t₁)) - max (-1 : ℝ) (min 1 (M * t₂))|
        ≤ |min 1 (M * t₁) - min 1 (M * t₂)| := abs_max_sub_max_le _ _ _
      _ ≤ |M * t₁ - M * t₂| := abs_min_sub_min_le _ _ _
      _ = M * |t₁ - t₂| := by rw [← mul_sub, abs_mul, abs_of_pos hM]
  · by_cases h1 : 1 ≤ M * t
    · have hφ1 : φ t = 1 := by dsimp [φ]; rw [min_eq_left h1, max_eq_right (by norm_num)]
      have ht0 : 0 ≤ t := by nlinarith
      rw [hφ1, mul_one, abs_of_nonneg ht0]
      linarith [show 0 ≤ 1 / M by positivity]
    · push Not at h1
      by_cases h2 : M * t ≤ -1
      · have hφ2 : φ t = -1 := by dsimp [φ]; rw [min_eq_right (by linarith), max_eq_left h2]
        have ht0 : t ≤ 0 := by nlinarith
        rw [hφ2, mul_neg_one, abs_of_nonpos ht0]
        linarith [show 0 ≤ 1 / M by positivity]
      · push Not at h2
        have hφ3 : φ t = M * t := by dsimp [φ]; rw [min_eq_right h1.le, max_eq_right h2.le]
        have htabs : |t| ≤ 1 / M := by
          have hMt : |M * t| ≤ 1 := abs_le.mpr ⟨h2.le, h1.le⟩
          rw [abs_mul, abs_of_pos hM, mul_comm, ← le_div_iff₀ hM] at hMt
          simpa only [one_div] using hMt
        rw [hφ3]
        have hsq : 0 ≤ M * t ^ 2 := mul_nonneg hM.le (sq_nonneg t)
        linarith [show t * (M * t) = M * t ^ 2 by ring]

private lemma exists_signClip_jackson_poly (k : ℕ) (hk : 1 ≤ k) {T : ℝ} [hT : Fact (0 < T)]
    (hT_eq : T = 2 * Real.pi) :
    let φ : ℝ → ℝ := fun t ↦ max (-1 : ℝ) (min 1 (((k : ℝ) / 64) * t))
    ∃ P : C(AddCircle T, ℂ),
      P ∈ AddCircle.trigPolySubspace T k ∧ ‖P‖ ≤ 1 ∧
        ∀ θ : ℝ, |(P (θ : AddCircle T)).re - φ (Real.cos θ)| ≤ 1 / 2 := by
  intro φ
  have hT_pos : 0 < T := hT.out
  let m : ℕ := k / 2 + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 (k / 2)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m2 : 2 * m - 2 ≤ k := by omega
  let M : ℝ := (k : ℝ) / 64
  have hM : 0 < M := by positivity
  obtain ⟨hφ_abs, hφ_lip, _⟩ := signClip_props hM
  let G : ℝ → ℂ := fun θ ↦ (φ (Real.cos θ) : ℂ)
  have hper : Function.Periodic G T := fun θ ↦ by
    dsimp [G]; rw [hT_eq, Real.cos_add_two_pi]
  have hcont : Continuous G :=
    Complex.continuous_ofReal.comp
      (continuous_const.max (continuous_const.min (continuous_const.mul Real.continuous_cos)))
  let f : C(AddCircle T, ℂ) := AddCircle.liftPeriodic G hper hcont
  have hf_norm : ‖f‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro u
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    change ‖f (θ : AddCircle T)‖ ≤ 1
    rw [AddCircle.liftPeriodic_coe]
    dsimp [G]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hφ_abs _
  have hf_lip (u v : AddCircle T) : ‖f u - f v‖ ≤ M * dist u v := by
    obtain ⟨θ, hv⟩ := QuotientAddGroup.mk'_surjective _ v
    have hv' : (θ : AddCircle T) = v := hv
    obtain ⟨η, hη_eq, hη_norm⟩ := AddCircle.exists_coe_eq_and_abs_eq_norm (u - v)
    have hu : u = ((θ + η : ℝ) : AddCircle T) := by
      have := congrArg (· + v) hη_eq
      rw [sub_add_cancel, ← hv'] at this
      rw [← this, QuotientAddGroup.mk_add]
      abel
    rw [hu, ← hv']
    change ‖f ((θ + η : ℝ) : AddCircle T) - f (θ : AddCircle T)‖ ≤
      M * dist ((θ + η : ℝ) : AddCircle T) (θ : AddCircle T)
    rw [AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe]
    dsimp [G]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc |φ (Real.cos (θ + η)) - φ (Real.cos θ)|
        ≤ M * |Real.cos (θ + η) - Real.cos θ| := hφ_lip _ _
      _ ≤ M * |(θ + η) - θ| := mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) hM.le
      _ = M * |η| := by ring_nf
      _ = M * ‖u - v‖ := by rw [hη_norm.1]
      _ = M * dist ((θ + η : ℝ) : AddCircle T) (θ : AddCircle T) := by
          rw [dist_eq_norm, ← hu, hv']
  have hmod : AddCircle.supModulus f (T / (m : ℝ)) ≤ M * (T / (m : ℝ)) := by
    simpa only [Real.rpow_one] using
      AddCircle.supModulus_le_of_norm_sub_le_mul_dist_rpow zero_le_one hM.le
        (fun u v ↦ by simpa only [Real.rpow_one] using hf_lip u v) (by positivity)
  let P : C(AddCircle T, ℂ) := AddCircle.circleJacksonMean m f
  have hP_err : ‖f - P‖ ≤ 1 / 2 := by
    have hsqrt2 : (1 : ℝ) + 1 / Real.sqrt 2 ≤ 2 := by
      have : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      linarith [one_div_le_one_div_of_le zero_lt_one this]
    have hT8 : T ≤ 8 := by rw [hT_eq]; linarith [Real.pi_lt_four]
    have hMm : M * (T / (m : ℝ)) ≤ 1 / 4 := by
      have hkm : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * m)
      have hM_le : M ≤ (m : ℝ) / 32 := by dsimp [M]; linarith
      calc M * (T / (m : ℝ))
          ≤ ((m : ℝ) / 32) * (8 / (m : ℝ)) :=
            mul_le_mul hM_le (div_le_div_of_nonneg_right hT8 hm_pos.le)
              (by positivity) (by positivity)
        _ = 1 / 4 := by field_simp [hm_pos.ne']; norm_num
    calc ‖f - P‖
        ≤ (1 + 1 / Real.sqrt 2) * AddCircle.supModulus f (T / (m : ℝ)) :=
          AddCircle.norm_sub_circleJacksonMean_le_div hm f
      _ ≤ 2 * (M * (T / (m : ℝ))) :=
          mul_le_mul hsqrt2 hmod (AddCircle.supModulus_nonneg _ _) (by positivity)
      _ ≤ 2 * (1 / 4) := by linarith
      _ = 1 / 2 := by norm_num
  refine ⟨P, AddCircle.trigPolySubspace_mono h2m2
      (AddCircle.circleJacksonMean_mem_trigPolySubspace hm f),
    (AddCircle.norm_circleJacksonMean_le m f).trans hf_norm, fun θ ↦ ?_⟩
  have hre : (P (θ : AddCircle T)).re - φ (Real.cos θ) = ((P - f) (θ : AddCircle T)).re := by
    rw [ContinuousMap.sub_apply, Complex.sub_re]
    have hft : f (θ : AddCircle T) = (φ (Real.cos θ) : ℂ) :=
      AddCircle.liftPeriodic_coe _ _ _ θ
    rw [hft, Complex.ofReal_re]
  rw [hre]
  exact (Complex.abs_re_le_norm _).trans
    (((P - f).norm_coe_le_norm _).trans (by rwa [norm_sub_rev]))

private lemma chebyshevSum_eval_cos (k : ℕ) {T : ℝ} [Fact (0 < T)] (hT_eq : T = 2 * Real.pi)
    (P : C(AddCircle T, ℂ)) (hP_mem : P ∈ AddCircle.trigPolySubspace T k) (θ : ℝ) :
    let c : ℤ → ℂ := fun j ↦ _root_.fourierCoeff P j
    (∑ j ∈ Finset.Icc (-(k : ℤ)) k, Polynomial.C (c j).re * Polynomial.Chebyshev.T ℝ j).eval
        (Real.cos θ) =
      ((P (θ : AddCircle T)).re + (P ((-θ : ℝ) : AddCircle T)).re) / 2 := by
  intro c
  have hP_sum : P = ∑ j ∈ Finset.Icc (-(k : ℤ)) k, c j • _root_.fourier (T := T) j := by
    have hsum := congrArg (AddCircle.trigPolySubspace T k).subtype
      ((AddCircle.trigPolyBasis (T := T) k).sum_repr ⟨P, hP_mem⟩)
    rw [map_sum] at hsum
    have hcoe : (∑ j : Finset.Icc (-(k : ℤ)) k,
        (AddCircle.trigPolySubspace T k).subtype
          ((AddCircle.trigPolyBasis (T := T) k).repr ⟨P, hP_mem⟩ j •
            AddCircle.trigPolyBasis (T := T) k j)) =
        ∑ j : Finset.Icc (-(k : ℤ)) k, c j.1 • _root_.fourier (T := T) j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((AddCircle.trigPolyBasis (T := T) k).repr ⟨P, hP_mem⟩ j •
        (AddCircle.trigPolyBasis (T := T) k j : C(AddCircle T, ℂ))) = _
      rw [AddCircle.trigPolyBasis_repr_apply, AddCircle.coe_trigPolyBasis]
    rw [hcoe, Finset.sum_coe_sort (Finset.Icc (-(k : ℤ)) k)
      (fun j ↦ c j • _root_.fourier (T := T) j)] at hsum
    exact hsum.symm
  have hev : (∑ j ∈ Finset.Icc (-(k : ℤ)) k,
        Polynomial.C (c j).re * Polynomial.Chebyshev.T ℝ j).eval (Real.cos θ) =
      ∑ j ∈ Finset.Icc (-(k : ℤ)) k, (c j).re * Real.cos ((j : ℝ) * θ) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.Chebyshev.T_real_cos]
  have hP_at (ψ : ℝ) : (P (ψ : AddCircle T)).re = ∑ j ∈ Finset.Icc (-(k : ℤ)) k,
      ((c j).re * Real.cos ((j : ℝ) * ψ) - (c j).im * Real.sin ((j : ℝ) * ψ)) := by
    conv_lhs => rw [hP_sum]
    rw [ContinuousMap.coe_sum, Finset.sum_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousMap.smul_apply, smul_eq_mul, _root_.fourier_coe_apply]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (ψ : ℂ) / (T : ℂ) =
        (((j : ℝ) * ψ : ℝ) : ℂ) * Complex.I := by
      rw [hT_eq]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi]
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.mul_re, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hev, hP_at θ, hP_at (-θ), ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_neg, Real.cos_neg, Real.sin_neg]
  ring

private lemma exists_ole_poly (k : ℕ) (hk : 1 ≤ k) :
    ∃ Q : ℝ[X], Q.degree ≤ k ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |Q.eval t| ≤ 1) ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, |t| / 2 - 64 / (k : ℝ) ≤ t * Q.eval t := by
  let T : ℝ := 2 * Real.pi
  have _ : Fact (0 < T) := ⟨by positivity⟩
  let M : ℝ := (k : ℝ) / 64
  have hM : 0 < M := by positivity
  let φ : ℝ → ℝ := fun t ↦ max (-1 : ℝ) (min 1 (M * t))
  have hφ_mul := (signClip_props hM).2.2
  obtain ⟨P, hP_mem, hP_norm, hP_err⟩ := exists_signClip_jackson_poly k hk (T := T) rfl
  let c : ℤ → ℂ := fun j ↦ _root_.fourierCoeff P j
  let Q : ℝ[X] := ∑ j ∈ Finset.Icc (-(k : ℤ)) k,
    Polynomial.C (c j).re * Polynomial.Chebyshev.T ℝ j
  have hQ_deg : Q.degree ≤ k := by
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    refine (Polynomial.degree_mul_le _ _).trans ?_
    have hjk : j.natAbs ≤ k := by have hmem := Finset.mem_Icc.mp hj; omega
    have hdegT : (Polynomial.Chebyshev.T ℝ j).degree ≤ (k : WithBot ℕ) := by
      rw [Polynomial.Chebyshev.degree_T]; exact_mod_cast hjk
    exact (add_le_add Polynomial.degree_C_le hdegT).trans (by simp)
  have hQ_eval (θ : ℝ) : Q.eval (Real.cos θ) =
      ((P (θ : AddCircle T)).re + (P ((-θ : ℝ) : AddCircle T)).re) / 2 :=
    chebyshevSum_eval_cos k (T := T) rfl P hP_mem θ
  refine ⟨Q, hQ_deg, ?_, ?_⟩
  · intro t ht
    let θ : ℝ := Real.arccos t
    rw [← Real.cos_arccos ht.1 ht.2, hQ_eval θ]
    have hb1 : |(P (θ : AddCircle T)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans ((P.norm_coe_le_norm _).trans hP_norm)
    have hb2 : |(P ((-θ : ℝ) : AddCircle T)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans ((P.norm_coe_le_norm _).trans hP_norm)
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact (div_le_one (two_pos : (0 : ℝ) < 2)).mpr ((abs_add_le _ _).trans (by linarith))
  · intro t ht
    let θ : ℝ := Real.arccos t
    have hcos : Real.cos θ = t := Real.cos_arccos ht.1 ht.2
    have herr1 : |(P (θ : AddCircle T)).re - φ t| ≤ 1 / 2 := by
      simpa only [hcos] using hP_err θ
    have herr2 : |(P ((-θ : ℝ) : AddCircle T)).re - φ t| ≤ 1 / 2 := by
      simpa only [Real.cos_neg, hcos] using hP_err (-θ)
    have herr_Q : |Q.eval t - φ t| ≤ 1 / 2 := by
      have hQ_t : Q.eval t =
          ((P (θ : AddCircle T)).re + (P ((-θ : ℝ) : AddCircle T)).re) / 2 := by
        rw [← hcos, hQ_eval θ]
      rw [hQ_t]
      have hdiff : ((P (θ : AddCircle T)).re + (P ((-θ : ℝ) : AddCircle T)).re) / 2 - φ t =
          (((P (θ : AddCircle T)).re - φ t) + ((P ((-θ : ℝ) : AddCircle T)).re - φ t)) / 2 := by
        ring
      rw [hdiff, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact (div_le_iff₀ (two_pos : (0 : ℝ) < 2)).mpr ((abs_add_le _ _).trans (by linarith))
    have hmul_err : -(|t| * (1 / 2)) ≤ t * (Q.eval t - φ t) := by
      have habs : |t * (Q.eval t - φ t)| ≤ |t| * (1 / 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left herr_Q (abs_nonneg t)
      exact neg_le_of_abs_le habs
    have h1M : 1 / M = 64 / (k : ℝ) := by dsimp [M]; ring
    linarith [hφ_mul t, h1M]

private lemma hasFourierDegreeLE_pow {n : ℕ} {g : Ω[Fin n] → ℝ} (hg : HasFourierDegreeLE 1 g)
    (j : ℕ) : HasFourierDegreeLE j (fun x ↦ g x ^ j) := by
  induction j with
  | zero => simp only [pow_zero]; exact hasFourierDegreeLE_const 0 1
  | succ j ih => simpa only [pow_succ] using ih.mul hg

private lemma hasFourierDegreeLE_eval_poly {n k : ℕ} {Q : ℝ[X]} (hQ : Q.degree ≤ k)
    {g : Ω[Fin n] → ℝ} (hg : HasFourierDegreeLE 1 g) :
    HasFourierDegreeLE k (fun x ↦ Q.eval (g x)) := by
  have heq : (fun x : Ω[Fin n] ↦ Q.eval (g x)) =
      fun x ↦ ∑ j ∈ Q.support, (fun y ↦ Q.coeff j * g y ^ j) x := by
    ext x; rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [heq]
  intro S hS
  rw [fourierCoeff_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_le : j ≤ k := by
    have hmem := Polynomial.le_degree_of_mem_supp j hj
    exact_mod_cast hmem.trans hQ
  exact ((hasFourierDegreeLE_pow hg j).smul (Q.coeff j)).mono hj_le S hS

end JacksonSignPoly

/-! ### 2. Oleszkiewicz's Inequality (`eq:ole`, `eq:ole0`) -/

section OleszkiewiczMain

/-- **Oleszkiewicz upper bound (arbitrary coefficients)**: for every `1 ≤ k`, `n : ℕ`, and
`a : Fin n → ℝ`,
`tailInfDist n k 1 (fun x ↦ ∑ i, a i * σ (x i)) ≤ TauCeti.seqKFunctional 2 ⊤ (k : ℝ) a`. -/
theorem tailInfDist_rademacherLin_le_seqKFunctional {k : ℕ} (hk : 1 ≤ k) {n : ℕ}
    (a : Fin n → ℝ) :
    tailInfDist n k 1 (fun x : Ω[Fin n] ↦ ∑ i : Fin n, a i * σ (x i)) ≤
      TauCeti.seqKFunctional 2 ⊤ (k : ℝ) a := by
  let f : Ω[Fin n] → ℝ := fun x ↦ ∑ i : Fin n, a i * σ (x i)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨h, hh, hh_norm, hh_eq⟩ :=
    exists_walshLowSubspace_cubeInner_eq_tailInfDist n k (r := ⊤) (s := 1) f
  have hdeg : HasFourierDegreeLE k h := (mem_walshLowSubspace_iff).mp hh
  have hnorm_le : ‖h‖ ≤ 1 := by
    rwa [← cubeELpNorm_top_eq_norm h]
  let y : Fin n → ℝ := fun i ↦ fourierCoeff h {i}
  have hy2 : ‖WithLp.toLp 2 y‖ ≤ 1 := by
    rw [PiLp.norm_eq_of_L2]
    have hsum_le : ∑ i : Fin n, ‖WithLp.toLp 2 y i‖ ^ 2 ≤ 1 := by
      have hsub : (Finset.univ.map ⟨fun i : Fin n ↦ ({i} : Finset (Fin n)),
          Finset.singleton_injective⟩) ⊆ Finset.univ := Finset.subset_univ _
      calc ∑ i : Fin n, ‖WithLp.toLp 2 y i‖ ^ 2
          = ∑ i : Fin n, fourierCoeff h {i} ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [y, Real.norm_eq_abs]
        _ = ∑ S ∈ Finset.univ.map ⟨fun i : Fin n ↦ ({i} : Finset (Fin n)),
              Finset.singleton_injective⟩, fourierCoeff h S ^ 2 := by rw [Finset.sum_map]; rfl
        _ ≤ ∑ S : Finset (Fin n), fourierCoeff h S ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
        _ = cubeExpect (fun x ↦ h x ^ 2) := (parseval h).symm
        _ ≤ cubeExpect (fun _ ↦ ‖h‖ ^ 2) := cubeExpect_mono fun x ↦ by
            have hx : |h x| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm h x
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
        _ = ‖h‖ ^ 2 := cubeExpect_const _
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg h) hnorm_le 2
        _ = 1 := one_pow 2
    exact (Real.sqrt_le_sqrt hsum_le).trans_eq Real.sqrt_one
  have hy1 : ‖WithLp.toLp 1 y‖ / (k : ℝ) ≤ 1 := by
    let x₀ : Ω[Fin n] := fun i ↦ if 0 ≤ y i then false else true
    have hproj : fourierLevelProj 1 h x₀ = ‖WithLp.toLp 1 y‖ := by
      classical
      rw [fourierLevelProj_def, Finset.powersetCard_one, Finset.sum_map, PiLp.norm_eq_of_L1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Function.Embedding.coeFn_mk, walshChar_singleton, Real.norm_eq_abs, y, x₀]
      split_ifs with h0
      · rw [boolSign_false, mul_one, abs_of_nonneg h0]
      · rw [boolSign_true, mul_neg_one, abs_of_neg (lt_of_not_ge h0)]
    have hfig := hdeg.norm_fourierLevelProj_le_factorial 1
    rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      norm_eq_of_fintype instFintypeBoolCube Pi.instFintype (fourierLevelProj 1 h),
      norm_eq_of_fintype instFintypeBoolCube Pi.instFintype h] at hfig
    have hnorm1 : ‖WithLp.toLp 1 y‖ ≤ (k : ℝ) := by
      have h1 : |fourierLevelProj 1 h x₀| ≤ ‖fourierLevelProj 1 h‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fourierLevelProj 1 h) x₀
      rw [hproj, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (hfig.trans (mul_le_of_le_one_right hk_pos.le hnorm_le))
    exact (div_le_one hk_pos).mpr hnorm1
  have hdot : tailInfDist n k 1 f = |dotProduct a y| := by
    calc tailInfDist n k 1 f
        = |tailInfDist n k 1 f| := (abs_of_nonneg (tailInfDist_nonneg n k 1 f)).symm
      _ = |cubeInner f h| := by rw [hh_eq]
      _ = |dotProduct a y| := by rw [cubeInner_rademacherLin]; rfl
  rw [hdot]
  have hmax : max ‖WithLp.toLp 2 y‖ (‖WithLp.toLp 1 y‖ / (k : ℝ)) ≤ 1 := max_le hy2 hy1
  exact (TauCeti.abs_dotProduct_le_seqKFunctional_mul_max
    (p₀ := 2) (p₁ := 1) (q₀ := 2) (q₁ := ⊤) hk_pos a y).trans
    (mul_le_of_le_one_right (TauCeti.seqKFunctional_nonneg hk_pos.le) hmax)

private lemma cubeELpNorm_comp_equiv {n : ℕ} (r : ℝ≥0∞) (Φ : Ω[Fin n] ≃ Ω[Fin n])
    (u : Ω[Fin n] → ℝ) : cubeELpNorm r (fun x ↦ u (Φ x)) = cubeELpNorm r u := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [cubeELpNorm_def, cubeELpNorm_def,
      eLpNorm_exponent_zero (memLp_uniformCubeMeasure 0 (fun x ↦ u (Φ x))).aestronglyMeasurable,
      eLpNorm_exponent_zero (memLp_uniformCubeMeasure 0 u).aestronglyMeasurable]
  · rcases eq_or_ne r ⊤ with rfl | hr_top
    · rw [cubeELpNorm_top_eq_norm, cubeELpNorm_top_eq_norm]
      refine le_antisymm ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun x ↦ ?_
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm u (Φ x)
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun y ↦ ?_
        have hy := norm_le_pi_norm (fun x ↦ u (Φ x)) (Φ.symm y)
        simpa only [Real.norm_eq_abs, Equiv.apply_symm_apply] using hy
    · rw [cubeELpNorm_eq_cubeLpNorm hr0 hr_top, cubeELpNorm_eq_cubeLpNorm hr0 hr_top,
        cubeLpNorm_def, cubeLpNorm_def]
      congr 1
      exact cubeExpect_comp_equiv Φ (fun x ↦ |u x| ^ r.toReal)

private lemma tailInfDist_comp_equiv {n k : ℕ} (r : ℝ≥0∞) (Φ : Ω[Fin n] ≃ Ω[Fin n])
    (hmem : ∀ g : Ω[Fin n] → ℝ,
      (fun x ↦ g (Φ x)) ∈ walshTailSubspace n k ↔ g ∈ walshTailSubspace n k)
    (f : Ω[Fin n] → ℝ) :
    tailInfDist n k r (fun x ↦ f (Φ x)) = tailInfDist n k r f := by
  refine le_antisymm ?_ ?_ <;> rw [le_tailInfDist_iff] <;> intro g hg
  · exact (tailInfDist_le ((hmem g).mpr hg)).trans_eq (cubeELpNorm_comp_equiv r Φ (f - g))
  · have hg' : (fun y ↦ g (Φ.symm y)) ∈ walshTailSubspace n k := by
      rw [← hmem (fun y ↦ g (Φ.symm y))]
      convert hg using 1
      ext x; simp
    refine (tailInfDist_le hg').trans_eq ?_
    refine (cubeELpNorm_comp_equiv r Φ (f - fun y ↦ g (Φ.symm y))).symm.trans ?_
    congr 1; ext x; simp [Pi.sub_apply]

private lemma tailInfDist_comp_perm {n k : ℕ} (r : ℝ≥0∞) (e : Fin n ≃ Fin n)
    (f : Ω[Fin n] → ℝ) :
    tailInfDist n k r (fun x : Ω[Fin n] ↦ f (x ∘ e)) = tailInfDist n k r f := by
  let Φ : Ω[Fin n] ≃ Ω[Fin n] :=
    ⟨fun x ↦ x ∘ e, fun y ↦ y ∘ e.symm, fun x ↦ by ext i; simp, fun y ↦ by ext i; simp⟩
  have hcoeff (u : Ω[Fin n] → ℝ) (S : Finset (Fin n)) :
      fourierCoeff (fun x ↦ u (Φ x)) S = fourierCoeff u (S.map e.symm.toEmbedding) := by
    rw [fourierCoeff_def, cubeInner_def, fourierCoeff_def, cubeInner_def]
    have hwalsh (x : Ω[Fin n]) : walshChar S x = walshChar (S.map e.symm.toEmbedding) (Φ x) := by
      rw [walshChar_def, walshChar_def, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Φ]
    have hfn : (fun x ↦ u (Φ x) * walshChar S x) =
        fun x ↦ u (Φ x) * walshChar (S.map e.symm.toEmbedding) (Φ x) :=
      funext fun x ↦ by rw [hwalsh x]
    rw [hfn]
    exact cubeExpect_comp_equiv Φ (fun y ↦ u y * walshChar (S.map e.symm.toEmbedding) y)
  have hmem (g : Ω[Fin n] → ℝ) :
      (fun x ↦ g (Φ x)) ∈ walshTailSubspace n k ↔ g ∈ walshTailSubspace n k := by
    simp only [mem_walshTailSubspace_iff]
    constructor
    · intro h S hS
      have h' := h (S.map e.toEmbedding) (by simpa using hS)
      rw [hcoeff] at h'
      have hmap : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by ext i; simp
      rwa [hmap] at h'
    · intro h S hS
      rw [hcoeff]
      exact h (S.map e.symm.toEmbedding) (by simpa using hS)
  exact tailInfDist_comp_equiv r Φ hmem f

private lemma tailInfDist_comp_signFlip {n k : ℕ} (r : ℝ≥0∞) (s : Fin n → Bool)
    (f : Ω[Fin n] → ℝ) :
    tailInfDist n k r (fun x : Ω[Fin n] ↦ f (fun i ↦ Bool.xor (x i) (s i))) =
      tailInfDist n k r f := by
  let Φ : Ω[Fin n] ≃ Ω[Fin n] :=
    ⟨fun x i ↦ Bool.xor (x i) (s i), fun y i ↦ Bool.xor (y i) (s i),
      fun x ↦ by ext i; cases hxi : x i <;> cases hsi : s i <;> simp [hxi, hsi],
      fun y ↦ by ext i; cases hyi : y i <;> cases hsi : s i <;> simp [hyi, hsi]⟩
  have hxor (b c : Bool) : σ (Bool.xor b c) = σ c * σ b := by
    cases b <;> cases c <;> simp [boolSign_false, boolSign_true]
  have hwalsh (S : Finset (Fin n)) (x : Ω[Fin n]) :
      walshChar S x = (∏ i ∈ S, σ (s i)) * walshChar S (Φ x) := by
    rw [walshChar_def, walshChar_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change σ (x i) = σ (s i) * σ (Bool.xor (x i) (s i))
    rw [hxor, ← mul_assoc, CommunicationComplexity.boolSign_mul_self, one_mul]
  have hcoeff (u : Ω[Fin n] → ℝ) (S : Finset (Fin n)) :
      fourierCoeff (fun x ↦ u (Φ x)) S = (∏ i ∈ S, σ (s i)) * fourierCoeff u S := by
    rw [fourierCoeff_def, cubeInner_def, fourierCoeff_def, cubeInner_def]
    have hfn : (fun x ↦ u (Φ x) * walshChar S x) =
        fun x ↦ (∏ i ∈ S, σ (s i)) * (u (Φ x) * walshChar S (Φ x)) :=
      funext fun x ↦ by rw [hwalsh S x]; ring
    rw [hfn, cubeExpect_smul]
    exact congrArg ((∏ i ∈ S, σ (s i)) * ·)
      (cubeExpect_comp_equiv Φ (fun y ↦ u y * walshChar S y))
  have hmem (g : Ω[Fin n] → ℝ) :
      (fun x ↦ g (Φ x)) ∈ walshTailSubspace n k ↔ g ∈ walshTailSubspace n k := by
    simp only [mem_walshTailSubspace_iff, hcoeff]
    have hprod_ne (S : Finset (Fin n)) : (∏ i ∈ S, σ (s i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
        rcases boolSign_eq_one_or_neg_one (s i) with h1 | h1 <;> rw [h1] <;> norm_num
    exact ⟨fun h S hS ↦ (mul_eq_zero.mp (h S hS)).resolve_left (hprod_ne S),
      fun h S hS ↦ by rw [h S hS, mul_zero]⟩
  exact tailInfDist_comp_equiv r Φ hmem f

private lemma tailInfDist_rademacherLin_absDescSort {n k : ℕ} (r : ℝ≥0∞) (a : Fin n → ℝ) :
    tailInfDist n k r (fun x : Ω[Fin n] ↦ ∑ i : Fin n, TauCeti.absDescSort a i * σ (x i)) =
      tailInfDist n k r (fun x : Ω[Fin n] ↦ ∑ i : Fin n, a i * σ (x i)) := by
  obtain ⟨e, ha_eq⟩ : ∃ e : Fin n ≃ Fin n, ∀ i, TauCeti.absDescSort a i = |a (e i)| :=
    ⟨Tuple.sortDesc (fun i ↦ |a i|), fun _ ↦ rfl⟩
  let s : Fin n → Bool := fun i ↦ decide (a (e i) < 0)
  have hs_eq (i : Fin n) : σ (s i) * a (e i) = |a (e i)| := by
    by_cases h : a (e i) < 0
    · simp [s, h, boolSign_true, abs_of_neg h]
    · simp [s, h, boolSign_false, abs_of_nonneg (not_lt.mp h)]
  have hxor (b c : Bool) : σ (Bool.xor b c) = σ c * σ b := by
    cases b <;> cases c <;> simp [boolSign_false, boolSign_true]
  have hflip : (fun x : Ω[Fin n] ↦ ∑ i : Fin n, TauCeti.absDescSort a i * σ (x i)) =
      fun x ↦ (fun y ↦ ∑ i : Fin n, a (e i) * σ (y i)) (fun i ↦ Bool.xor (x i) (s i)) := by
    ext x
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ha_eq, ← hs_eq, hxor]
    ring
  rw [hflip]
  refine (tailInfDist_comp_signFlip r s (fun y ↦ ∑ i : Fin n, a (e i) * σ (y i))).trans ?_
  have hperm : (fun x : Ω[Fin n] ↦ ∑ i : Fin n, a (e i) * σ (x i)) =
      fun x ↦ (fun y ↦ ∑ j : Fin n, a j * σ (y j)) (x ∘ e.symm) := by
    ext x
    refine (Finset.sum_congr rfl fun i _ ↦ by
      simp only [Equiv.symm_apply_apply]).trans
        (e.sum_comp (fun j ↦ a j * σ (x (e.symm j))))
  rw [hperm]
  exact tailInfDist_comp_perm r e.symm (fun y ↦ ∑ j : Fin n, a j * σ (y j))

private lemma trunc_l1_le_sqrt_mul_l2 {n m s : ℕ} (hm : m ≤ s ^ 2) {b : Fin n → ℝ}
    (hb0 : ∀ i, 0 ≤ b i) (hb_supp : ∀ i : Fin n, ¬ (i : ℕ) < m → b i = 0) :
    ‖WithLp.toLp 1 b‖ ≤ (s : ℝ) * ‖WithLp.toLp 2 b‖ := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m
  have hS_card : S.card ≤ s ^ 2 := by
    have hinj : Function.Injective (fun x : S ↦
        (⟨(x.1 : ℕ), (Finset.mem_filter.mp x.2).2⟩ : Fin m)) :=
      fun x y hxy ↦ Subtype.ext (Fin.ext (Fin.mk.inj hxy))
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_coe, Fintype.card_fin] at hle
    exact hle.trans hm
  have hsum_S : ∑ i ∈ S, b i = ‖WithLp.toLp 1 b‖ := by
    rw [PiLp.norm_eq_of_L1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.toLp_apply, Real.norm_eq_abs, abs_of_nonneg (hb0 i)]
    split_ifs with hi
    · rfl
    · exact (hb_supp i hi).symm
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ ↦ (1 : ℝ)) b
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsum_S] at hcs
  have hsqrt_S : Real.sqrt (S.card : ℝ) ≤ (s : ℝ) := by
    have hle_s2 : (S.card : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hS_card
    exact (Real.sqrt_le_sqrt hle_s2).trans_eq (Real.sqrt_sq (Nat.cast_nonneg s))
  have hb2 : Real.sqrt (∑ i ∈ S, b i ^ 2) ≤ ‖WithLp.toLp 2 b‖ := by
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt
      ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq ?_)
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
  exact hcs.trans (mul_le_mul hsqrt_S hb2 (Real.sqrt_nonneg _) (Nat.cast_nonneg s))

private lemma trunc_rademacher_ole_test_bound {k n : ℕ} (m : ℕ) {a b : Fin n → ℝ}
    (hb_eq : ∀ i : Fin n, (i : ℕ) < m → b i = a i)
    (hb_supp : ∀ i : Fin n, ¬ (i : ℕ) < m → b i = 0)
    {L : ℝ} (hL : ∀ x : Ω[Fin n], |∑ i : Fin n, b i * σ (x i)| ≤ L) (hL_pos : 0 < L)
    {Q : ℝ[X]} (hQ_deg : Q.degree ≤ k) (hQ_abs : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Q.eval t| ≤ 1) :
    let f : Ω[Fin n] → ℝ := fun x ↦ ∑ i : Fin n, a i * σ (x i)
    let fb : Ω[Fin n] → ℝ := fun x ↦ ∑ i : Fin n, b i * σ (x i)
    let h : Ω[Fin n] → ℝ := fun x ↦ Q.eval (fb x / L)
    |cubeInner fb h| ≤ tailInfDist n k 1 f := by
  intro f fb h
  have hh_mem : h ∈ walshLowSubspace n k := by
    rw [mem_walshLowSubspace_iff]
    have hfb_div : HasFourierDegreeLE 1 (fun x ↦ fb x / L) := by
      simpa only [div_eq_mul_inv, mul_comm _ L⁻¹] using
        (hasFourierDegreeLE_rademacherLin b).smul L⁻¹
    exact hasFourierDegreeLE_eval_poly hQ_deg hfb_div
  have hfb_div_mem (x : Ω[Fin n]) : fb x / L ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hL_pos]
    exact (div_le_one hL_pos).mpr (hL x)
  have hh_norm : cubeELpNorm ⊤ h ≤ 1 := by
    rw [cubeELpNorm_top_eq_norm]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ by
      simpa only [Real.norm_eq_abs, h] using hQ_abs _ (hfb_div_mem x)
  have hh_coeff (i : Fin n) (hi : ¬ (i : ℕ) < m) : fourierCoeff h {i} = 0 := by
    have hflip_fb (x : Ω[Fin n]) : fb (flipCoord i x) = fb x := by
      dsimp [fb]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : (j : ℕ) < m
      · have hij : j ≠ i := fun hji ↦ hi (hji ▸ hj)
        rw [flipCoord_of_ne x hij]
      · simp [hb_supp j hj]
    have hflip_h (x : Ω[Fin n]) : h (flipCoord i x) = h x := by dsimp [h]; rw [hflip_fb]
    have hswap := cubeExpect_flipCoord i (fun x ↦ h x * walshChar {i} x)
    simp only [hflip_h, walshChar_flipCoord, Finset.mem_singleton, ↓reduceIte, mul_neg,
      cubeExpect_neg] at hswap
    rw [fourierCoeff_def, cubeInner_def]
    linarith
  have hinner_eq : cubeInner f h = cubeInner fb h := by
    rw [cubeInner_rademacherLin, cubeInner_rademacherLin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < m
    · rw [hb_eq i hi]
    · rw [hb_supp i hi, zero_mul, hh_coeff i hi, mul_zero]
  rw [← hinner_eq, le_tailInfDist_iff]
  intro g hg
  rw [cubeInner_sub_walshTail hg hh_mem]
  calc |cubeInner (f - g) h|
      ≤ cubeELpNorm 1 (f - g) * cubeELpNorm ⊤ h :=
        abs_cubeInner_le_cubeELpNorm_mul (r := 1) (s := ⊤) (f - g) h
    _ ≤ cubeELpNorm 1 (f - g) * 1 := mul_le_mul_of_nonneg_left hh_norm (cubeELpNorm_nonneg 1 _)
    _ = cubeELpNorm 1 (f - g) := mul_one _

private lemma trunc_l2_le_tailInfDist_of_ge_512 {k n : ℕ} (hk : 512 ≤ k) {a : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) :
    let m : ℕ := min n ((k / 512) ^ 2)
    let b : Fin n → ℝ := fun i ↦ if (i : ℕ) < m then a i else 0
    (1 / 8 : ℝ) * ‖WithLp.toLp 2 b‖ ≤
      tailInfDist n k 1 (fun x : Ω[Fin n] ↦ ∑ i : Fin n, a i * σ (x i)) := by
  intro m b
  let s : ℕ := k / 512
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hb0 (i : Fin n) : 0 ≤ b i := by dsimp [b]; split_ifs; exacts [ha0 i, le_rfl]
  let f : Ω[Fin n] → ℝ := fun x ↦ ∑ i : Fin n, a i * σ (x i)
  let fb : Ω[Fin n] → ℝ := fun x ↦ ∑ i : Fin n, b i * σ (x i)
  let L : ℝ := ‖WithLp.toLp 1 b‖
  have hL_eq : L = ∑ i : Fin n, b i := by
    rw [show L = ‖WithLp.toLp 1 b‖ from rfl, PiLp.norm_eq_of_L1]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [PiLp.toLp_apply, Real.norm_eq_abs, abs_of_nonneg (hb0 i)]
  by_cases hL0 : L = 0
  · have hb_zero : ∀ i : Fin n, b i = 0 := by
      rw [hL_eq] at hL0
      exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hb0 j)).mp hL0 i
        (Finset.mem_univ i)
    have hb2_zero : ‖WithLp.toLp 2 b‖ = 0 := by
      rw [PiLp.norm_eq_of_L2]
      simp [hb_zero]
    rw [hb2_zero, mul_zero]
    exact tailInfDist_nonneg n k 1 f
  have hL_pos : 0 < L := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
  obtain ⟨Q, hQ_deg, hQ_abs, hQ_mul⟩ := exists_ole_poly k hk1
  let h : Ω[Fin n] → ℝ := fun x ↦ Q.eval (fb x / L)
  have hfb_le_L (x : Ω[Fin n]) : |fb x| ≤ L := by
    calc |∑ i : Fin n, b i * σ (x i)|
        ≤ ∑ i : Fin n, |b i * σ (x i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, b i := Finset.sum_congr rfl fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (hb0 i)]
          rcases boolSign_eq_one_or_neg_one (x i) with h1 | h1 <;> rw [h1] <;> simp
      _ = L := hL_eq.symm
  have hfb_div_mem (x : Ω[Fin n]) : fb x / L ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hL_pos]
    exact (div_le_one hL_pos).mpr (hfb_le_L x)
  have hinner_le_dist : |cubeInner fb h| ≤ tailInfDist n k 1 f :=
    trunc_rademacher_ole_test_bound m (fun i hi ↦ by simp [b, hi])
      (fun i hi ↦ by simp [b, hi]) hfb_le_L hL_pos hQ_deg hQ_abs
  have hL_cs : L ≤ (s : ℝ) * ‖WithLp.toLp 2 b‖ :=
    trunc_l1_le_sqrt_mul_l2 (m := m) (Nat.min_le_right n (s ^ 2)) hb0 fun i hi ↦ by simp [b, hi]
  have hpt : ∀ x : Ω[Fin n], |fb x| / 2 - (64 / (k : ℝ)) * L ≤ fb x * h x := fun x ↦ by
    have hm := mul_le_mul_of_nonneg_left (hQ_mul (fb x / L) (hfb_div_mem x)) hL_pos.le
    have h1 : L * (|fb x / L| / 2 - 64 / (k : ℝ)) = |fb x| / 2 - (64 / (k : ℝ)) * L := by
      rw [abs_div, abs_of_pos hL_pos]; field_simp [hL_pos.ne']
    have h2 : L * ((fb x / L) * Q.eval (fb x / L)) = fb x * h x := by
      dsimp [h]; field_simp [hL_pos.ne']
    linarith
  have hexp : cubeExpect (fun x ↦ |fb x|) / 2 - (64 / (k : ℝ)) * L ≤ cubeInner fb h := by
    have hmono := cubeExpect_mono hpt
    rw [cubeExpect_sub, cubeExpect_const,
      show (fun x : Ω[Fin n] ↦ |fb x| / 2) = fun x ↦ (1 / 2 : ℝ) * |fb x| by ext x; ring,
      cubeExpect_smul] at hmono
    rw [cubeInner_def]
    linarith
  have hrad : (1 / Real.sqrt 2) * ‖WithLp.toLp 2 b‖ ≤ cubeExpect (fun x ↦ |fb x|) := by
    rw [cubeExpect_abs_rademacher_eq_rademacherMoment_one]
    exact PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one b
  have h14 : (1 / 4 : ℝ) * ‖WithLp.toLp 2 b‖ ≤ cubeExpect (fun x ↦ |fb x|) / 2 := by
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
    have h12 : (1 / 4 : ℝ) ≤ (1 / Real.sqrt 2) / 2 := by
      calc (1 / 4 : ℝ) = 1 / (2 * 2) := by norm_num
        _ ≤ 1 / (Real.sqrt 2 * 2) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        _ = (1 / Real.sqrt 2) / 2 := by ring
    calc (1 / 4 : ℝ) * ‖WithLp.toLp 2 b‖
        ≤ ((1 / Real.sqrt 2) / 2) * ‖WithLp.toLp 2 b‖ :=
          mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
      _ = ((1 / Real.sqrt 2) * ‖WithLp.toLp 2 b‖) / 2 := by ring
      _ ≤ cubeExpect (fun x ↦ |fb x|) / 2 := by linarith
  have h64_le : (64 / (k : ℝ)) * L ≤ (1 / 8 : ℝ) * ‖WithLp.toLp 2 b‖ := by
    have hs_le : (s : ℝ) ≤ (k : ℝ) / 512 := by
      have : (512 : ℝ) * (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.mul_div_le k 512
      linarith
    calc (64 / (k : ℝ)) * L
        ≤ (64 / (k : ℝ)) * ((s : ℝ) * ‖WithLp.toLp 2 b‖) :=
          mul_le_mul_of_nonneg_left hL_cs (by positivity)
      _ ≤ (64 / (k : ℝ)) * (((k : ℝ) / 512) * ‖WithLp.toLp 2 b‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs_le (norm_nonneg _))
            (by positivity)
      _ = ((k : ℝ) / (k : ℝ)) * (1 / 8 : ℝ) * ‖WithLp.toLp 2 b‖ := by ring
      _ = (1 / 8 : ℝ) * ‖WithLp.toLp 2 b‖ := by rw [div_self hk_pos.ne', one_mul]
  have hinner_ge : (1 / 8 : ℝ) * ‖WithLp.toLp 2 b‖ ≤ cubeInner fb h := by linarith
  exact (hinner_ge.trans (le_abs_self _)).trans hinner_le_dist

private lemma holmstedtTwoTopMin_le_trunc_l2 {k n : ℕ} (hk : 512 ≤ k) {a : Fin n → ℝ}
    (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) :
    let m : ℕ := min n ((k / 512) ^ 2)
    let b : Fin n → ℝ := fun i ↦ if (i : ℕ) < m then a i else 0
    TauCeti.holmstedtTwoTopMin (k : ℝ) a ≤ 1025 * ‖WithLp.toLp 2 b‖ := by
  intro m b
  let s : ℕ := k / 512
  have hs_pos : 1 ≤ s := by omega
  have hs_real_pos : (0 : ℝ) < s := by exact_mod_cast hs_pos
  have hk_le_1024s : (k : ℝ) ≤ 1024 * (s : ℝ) := by
    have : k ≤ 1024 * s := by omega
    exact_mod_cast this
  have hb2_eq : ‖WithLp.toLp 2 b‖ =
      Real.sqrt (∑ i : Fin n, if (i : ℕ) < m then a i ^ 2 else 0) := by
    rw [PiLp.norm_eq_of_L2]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
    dsimp [b]; split_ifs <;> simp
  by_cases hmn : m = n
  · rw [TauCeti.holmstedtTwoTopMin_def]
    refine (Finset.inf'_le (f := fun r : Fin (n + 1) ↦
      Real.sqrt (∑ i : Fin n, if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) +
        (k : ℝ) * (if h : (r : ℕ) < n then |a ⟨r, h⟩| else 0))
      (Finset.mem_univ ⟨n, Nat.lt_succ_self n⟩)).trans ?_
    simp only [lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero, ← hmn, ← hb2_eq]
    linarith [norm_nonneg (WithLp.toLp 2 b)]
  · have hmlt : m < n := lt_of_le_of_ne (Nat.min_le_left n (s ^ 2)) hmn
    have hm_eq : m = s ^ 2 := by have : m = min n (s ^ 2) := rfl; omega
    let rFin : Fin (n + 1) := ⟨m, Nat.lt_succ_of_lt hmlt⟩
    have htail_le : a ⟨m, hmlt⟩ ≤ ‖WithLp.toLp 2 b‖ / (s : ℝ) := by
      rw [le_div_iff₀ hs_real_pos]
      have hsq : (s : ℝ) ^ 2 * a ⟨m, hmlt⟩ ^ 2 ≤ ‖WithLp.toLp 2 b‖ ^ 2 := by
        rw [hb2_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)]
        let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m
        have hS_card : S.card = m := by
          have heq : S = Finset.univ.map (Fin.castLEEmb hmlt.le) := by
            ext j
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Fin.castLEEmb_apply]
            exact ⟨fun hj ↦ ⟨⟨j, hj⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
          rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hmR : (m : ℝ) = (s : ℝ) ^ 2 := by exact_mod_cast hm_eq
        calc (s : ℝ) ^ 2 * a ⟨m, hmlt⟩ ^ 2
            = (m : ℝ) * a ⟨m, hmlt⟩ ^ 2 := by rw [hmR]
          _ = ∑ _i ∈ S, a ⟨m, hmlt⟩ ^ 2 := by rw [Finset.sum_const, hS_card, nsmul_eq_mul]
          _ ≤ ∑ i ∈ S, a i ^ 2 := Finset.sum_le_sum fun i hi ↦ by
              have hik : (i : ℕ) ≤ m := (Finset.mem_filter.mp hi).2.le
              exact pow_le_pow_left₀ (ha0 _) (ha (Fin.le_def.mpr hik)) 2
          _ = ∑ i : Fin n, if (i : ℕ) < m then a i ^ 2 else 0 := by rw [Finset.sum_filter]
      have hsq_rt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs_real_pos.le,
        Real.sqrt_sq (ha0 _), Real.sqrt_sq (norm_nonneg _), mul_comm] at hsq_rt
      exact hsq_rt
    rw [TauCeti.holmstedtTwoTopMin_def]
    refine (Finset.inf'_le (f := fun r : Fin (n + 1) ↦
      Real.sqrt (∑ i : Fin n, if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) +
        (k : ℝ) * (if h : (r : ℕ) < n then |a ⟨r, h⟩| else 0))
      (Finset.mem_univ rFin)).trans ?_
    simp only [rFin, hmlt, ↓reduceDIte, abs_of_nonneg (ha0 ⟨m, hmlt⟩), ← hb2_eq]
    have hk_div_s : (k : ℝ) / (s : ℝ) ≤ 1024 := (div_le_iff₀ hs_real_pos).mpr hk_le_1024s
    calc ‖WithLp.toLp 2 b‖ + (k : ℝ) * a ⟨m, hmlt⟩
        ≤ ‖WithLp.toLp 2 b‖ + (k : ℝ) * (‖WithLp.toLp 2 b‖ / (s : ℝ)) := by gcongr
      _ = ‖WithLp.toLp 2 b‖ + ((k : ℝ) / (s : ℝ)) * ‖WithLp.toLp 2 b‖ := by ring
      _ ≤ ‖WithLp.toLp 2 b‖ + 1024 * ‖WithLp.toLp 2 b‖ := by gcongr
      _ = 1025 * ‖WithLp.toLp 2 b‖ := by ring

private lemma rademacherLin_trunc_lower {k n : ℕ} (hk : 1 ≤ k) {a : Fin n → ℝ}
    (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) :
    (1 / 8200 : ℝ) * TauCeti.holmstedtTwoTopMin (k : ℝ) a ≤
      tailInfDist n k 1 (fun x : Ω[Fin n] ↦ ∑ i : Fin n, a i * σ (x i)) := by
  let f : Ω[Fin n] → ℝ := fun x ↦ ∑ i : Fin n, a i * σ (x i)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hle : TauCeti.holmstedtTwoTopMin (k : ℝ) a ≤ 0 := by
      rw [TauCeti.holmstedtTwoTopMin_def]
      exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 1))).trans_eq (by simp)
    have hge : 0 ≤ TauCeti.holmstedtTwoTopMin (k : ℝ) a := by
      rw [TauCeti.holmstedtTwoTopMin_def]
      exact Finset.le_inf' Finset.univ_nonempty _ fun r _ ↦
        add_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg (Nat.cast_nonneg k) (by split_ifs; exacts [abs_nonneg _, le_rfl]))
    rw [le_antisymm hle hge, mul_zero]
    exact tailInfDist_nonneg 0 k 1 f
  by_cases hk_small : k < 512
  · have hk1 : (k : ℝ) ≤ 511 := by exact_mod_cast Nat.le_pred_of_lt hk_small
    let i₀ : Fin n := ⟨0, hn_pos⟩
    have hinf_le : TauCeti.holmstedtTwoTopMin (k : ℝ) a ≤ (k : ℝ) * a i₀ := by
      rw [TauCeti.holmstedtTwoTopMin_def]
      refine (Finset.inf'_le (f := fun r : Fin (n + 1) ↦
        Real.sqrt (∑ i : Fin n, if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) +
          (k : ℝ) * (if h : (r : ℕ) < n then |a ⟨r, h⟩| else 0))
        (Finset.mem_univ (0 : Fin (n + 1)))).trans_eq ?_
      simp [hn_pos, abs_of_nonneg (ha0 i₀), i₀]
    have ha0_le : a i₀ ≤ tailInfDist n k 1 f := by
      have hw : walshChar {i₀} ∈ walshLowSubspace n k :=
        walshChar_mem_walshLowSubspace (by simpa using hk)
      have hw_ne : (walshChar {i₀} : Ω[Fin n] → ℝ) ≠ 0 := fun h ↦ by
        have h0 := congrFun h (fun _ ↦ false)
        simp [walshChar_singleton, boolSign_false] at h0
      have hw_norm : ‖(walshChar {i₀} : Ω[Fin n] → ℝ)‖ = 1 :=
        le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ by
          simpa only [Real.norm_eq_abs, abs_walshChar] using le_rfl)
          (by simpa only [Real.norm_eq_abs, abs_walshChar] using
            norm_le_pi_norm (walshChar {i₀} : Ω[Fin n] → ℝ) (fun _ ↦ false))
      have hinner : cubeInner f (walshChar {i₀}) = a i₀ := by
        simpa [fourierCoeff_def] using fourierCoeff_rademacherLin_singleton a i₀
      have hdiv := abs_cubeInner_div_norm_le_tailInfDist (f := f) hw hw_ne
      rwa [hinner, hw_norm, div_one, abs_of_nonneg (ha0 i₀)] at hdiv
    have hk_le_8200 : (k : ℝ) ≤ 8200 := by linarith
    calc (1 / 8200 : ℝ) * TauCeti.holmstedtTwoTopMin (k : ℝ) a
        ≤ (1 / 8200 : ℝ) * ((k : ℝ) * a i₀) := mul_le_mul_of_nonneg_left hinf_le (by norm_num)
      _ ≤ (1 / 8200 : ℝ) * (8200 * tailInfDist n k 1 f) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hk_le_8200 ha0_le (ha0 i₀) (by norm_num)) (by norm_num)
      _ = tailInfDist n k 1 f := by ring
  · have hk512 : 512 ≤ k := not_lt.mp hk_small
    have hdist_ge := trunc_l2_le_tailInfDist_of_ge_512 hk512 ha0
    have hH_le := holmstedtTwoTopMin_le_trunc_l2 hk512 ha ha0
    linarith

/-- **Oleszkiewicz's inequality (general `seqKFunctional` form)**: for every `1 ≤ k`, `n : ℕ`,
and arbitrary `a : Fin n → ℝ`, `(1 / 8200) * TauCeti.seqKFunctional 2 ⊤ k a ≤
tailInfDist n k 1 f_a ≤ TauCeti.seqKFunctional 2 ⊤ k a`. -/
theorem oleszkiewicz_seqKFunctional_equiv {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (a : Fin n → ℝ) :
    (1 / 8200 : ℝ) * TauCeti.seqKFunctional 2 ⊤ (k : ℝ) a ≤
        tailInfDist n k 1 (fun x : Ω[Fin n] ↦ ∑ i : Fin n, a i * σ (x i)) ∧
      tailInfDist n k 1 (fun x : Ω[Fin n] ↦ ∑ i : Fin n, a i * σ (x i)) ≤
        TauCeti.seqKFunctional 2 ⊤ (k : ℝ) a := by
  refine ⟨?_, tailInfDist_rademacherLin_le_seqKFunctional hk a⟩
  let a' : Fin n → ℝ := TauCeti.absDescSort a
  have ha' : Antitone a' := TauCeti.antitone_absDescSort a
  have ha'0 : ∀ i, 0 ≤ a' i := TauCeti.absDescSort_nonneg a
  have hlow := rademacherLin_trunc_lower hk ha' ha'0
  have hholm := (TauCeti.holmstedtTwoTopMin_equiv_seqKFunctional (Nat.cast_nonneg k) ha' ha'0).2
  rw [TauCeti.seqKFunctional_absDescSort 2 ⊤ (Nat.cast_nonneg k) a] at hholm
  rw [tailInfDist_rademacherLin_absDescSort 1 a] at hlow
  linarith

/-- **Oleszkiewicz's inequality (`eq:ole`, `main.tex:173–176`)**: for every `1 ≤ k` and antitone
nonnegative `a : Fin n → ℝ`, `tailInfDist n k 1 (fun x ↦ ∑ i, a i * boolSign (x i))` is
universally equivalent to the Holmstedt `(2, ⊤)` minimum
`min_{r ∈ {0, ..., n}} ((∑_{i < r} a i ^ 2) ^ (1 / 2) + k * a_r)`. -/
theorem oleszkiewicz_tailInfDist_equiv {k : ℕ} (hk : 1 ≤ k) {n : ℕ} {a : Fin n → ℝ}
    (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) :
    (1 / 8200 : ℝ) * (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty (fun r ↦
      Real.sqrt (∑ i : Fin n, if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) +
        (k : ℝ) * (if h : (r : ℕ) < n then a ⟨r, h⟩ else 0)) ≤
      tailInfDist n k 1 (fun x : Ω[Fin n] ↦ ∑ i : Fin n, a i * σ (x i)) ∧
    tailInfDist n k 1 (fun x : Ω[Fin n] ↦ ∑ i : Fin n, a i * σ (x i)) ≤
      (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty (fun r ↦
        Real.sqrt (∑ i : Fin n, if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) +
          (k : ℝ) * (if h : (r : ℕ) < n then a ⟨r, h⟩ else 0)) := by
  rw [holmstedtTwoTop_eq_min k ha0]
  have h1 := rademacherLin_trunc_lower hk ha ha0
  have h2 := (tailInfDist_rademacherLin_le_seqKFunctional hk a).trans
    (TauCeti.holmstedtTwoTopMin_equiv_seqKFunctional (Nat.cast_nonneg k) ha ha0).2
  exact ⟨h1, h2⟩

/-- **Oleszkiewicz's inequality for the Rademacher sum (`eq:ole0`, `main.tex:167–170`)**: for all
`1 ≤ k` and `n : ℕ`,
`(1 / 8200) * min (k : ℝ) (Real.sqrt n) ≤ tailInfDist n k 1 (rademacherSum n) ≤
min (k : ℝ) (Real.sqrt n)`. -/
theorem oleszkiewicz_rademacherSum_equiv {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (1 / 8200 : ℝ) * min (k : ℝ) (Real.sqrt n) ≤ tailInfDist n k 1 (rademacherSum n) ∧
      tailInfDist n k 1 (rademacherSum n) ≤ min (k : ℝ) (Real.sqrt n) := by
  let a : Fin n → ℝ := fun _ ↦ 1
  have ha : Antitone a := fun _ _ _ ↦ le_rfl
  have ha0 : ∀ i, 0 ≤ a i := fun _ ↦ zero_le_one
  have hrad : rademacherSum n = fun x : Ω[Fin n] ↦ ∑ i : Fin n, a i * σ (x i) := by
    ext x; simp [rademacherSum_def, a]
  have hmin : (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty (fun r ↦
      Real.sqrt (∑ i : Fin n, if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) +
        (k : ℝ) * (if h : (r : ℕ) < n then a ⟨r, h⟩ else 0)) =
      min (k : ℝ) (Real.sqrt n) := by
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : min (k : ℝ) (Real.sqrt ((0 : ℕ) : ℝ)) = 0 := by simp
      rw [h0]
      refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 1))).trans_eq (by simp))
        (Finset.le_inf' Finset.univ_nonempty _ fun r _ ↦ by simp)
    · refine le_antisymm (le_min ?_ ?_) (Finset.le_inf' _ _ fun r _ ↦ ?_)
      · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (n + 1)))).trans_eq ?_
        simp [Nat.pos_of_ne_zero hn0, a]
      · refine (Finset.inf'_le _ (Finset.mem_univ ⟨n, Nat.lt_succ_self n⟩)).trans_eq ?_
        simp [a]
      · by_cases hr : (r : ℕ) < n
        · calc min (k : ℝ) (Real.sqrt n)
              ≤ (k : ℝ) := min_le_left _ _
            _ ≤ Real.sqrt (∑ i : Fin n, if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) +
                  (k : ℝ) * a ⟨r, hr⟩ := by
                simp only [a, mul_one]
                linarith [Real.sqrt_nonneg
                  (∑ i : Fin n, if (i : ℕ) < (r : ℕ) then (1 : ℝ) ^ 2 else 0)]
            _ = Real.sqrt (∑ i : Fin n, if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) +
                  (k : ℝ) * (if h : (r : ℕ) < n then a ⟨r, h⟩ else 0) := by simp [hr]
        · have hrn : (r : ℕ) = n := by omega
          have hsum : ∑ i : Fin n, (if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) = (n : ℝ) := by
            have hcongr : ∀ i : Fin n,
                (if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) = 1 := fun i ↦ by
              simp [a, hrn, i.isLt]
            simp [Finset.sum_congr rfl fun i _ ↦ hcongr i]
          simp only [hr, ↓reduceDIte, mul_zero, add_zero, hsum]
          exact min_le_right _ _
  have hole := oleszkiewicz_tailInfDist_equiv hk ha ha0
  rw [← hrad, hmin] at hole
  exact hole

end OleszkiewiczMain

/-! ### 3. Dual Oleszkiewicz Equivalence (`Remark 3`) -/

section OleszkiewiczDual

private lemma oleszkiewicz_dual_lower {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (a : Fin n → ℝ) :
    let Z : Submodule ℝ (Ω[Fin n] → ℝ) := walshBandSubspace n (insert 0 (Finset.Icc 2 k))
    let f_a : Ω[Fin n] → ℝ := fun x ↦ ∑ i : Fin n, a i * σ (x i)
    max ‖WithLp.toLp 2 a‖ (‖WithLp.toLp 1 a‖ / (k : ℝ)) ≤
      Metric.infDist f_a (Z : Set (Ω[Fin n] → ℝ)) := by
  intro Z f_a
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Metric.le_infDist ⟨0, Z.zero_mem⟩]
  intro g hg
  rw [dist_eq_norm]
  let h : Ω[Fin n] → ℝ := f_a - g
  have hh_mem : h ∈ walshLowSubspace n k := by
    have hf_mem : f_a ∈ walshLowSubspace n k :=
      walshLowSubspace_mono hk (hasFourierDegreeLE_rademacherLin a)
    have hg_mem : g ∈ walshLowSubspace n k := by
      rw [walshLowSubspace_eq_walshBandSubspace]
      refine walshBandSubspace_mono ?_ hg
      intro j hj
      rw [Finset.mem_range]
      rcases Finset.mem_insert.mp hj with rfl | hj2
      · omega
      · have := (Finset.mem_Icc.mp hj2).2; omega
    exact (walshLowSubspace n k).sub_mem hf_mem hg_mem
  have hcoeff (i : Fin n) : fourierCoeff h {i} = a i := by
    change fourierCoeff (fun x ↦ f_a x - g x) {i} = a i
    rw [fourierCoeff_sub, fourierCoeff_rademacherLin_singleton,
      (mem_walshBandSubspace_iff.mp hg) {i} (by simp), sub_zero]
  have h2 : ‖WithLp.toLp 2 a‖ ≤ ‖f_a - g‖ := by
    rw [PiLp.norm_eq_of_L2]
    have hsub : (Finset.univ.map ⟨fun i : Fin n ↦ ({i} : Finset (Fin n)),
        Finset.singleton_injective⟩) ⊆ Finset.univ := Finset.subset_univ _
    have hsq : ∑ i : Fin n, ‖WithLp.toLp 2 a i‖ ^ 2 ≤ ‖f_a - g‖ ^ 2 := by
      calc ∑ i : Fin n, ‖WithLp.toLp 2 a i‖ ^ 2
          = ∑ i : Fin n, fourierCoeff h {i} ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [hcoeff i, Real.norm_eq_abs]
        _ = ∑ S ∈ Finset.univ.map ⟨fun i : Fin n ↦ ({i} : Finset (Fin n)),
              Finset.singleton_injective⟩, fourierCoeff h S ^ 2 := by rw [Finset.sum_map]; rfl
        _ ≤ ∑ S : Finset (Fin n), fourierCoeff h S ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
        _ = cubeExpect (fun x ↦ h x ^ 2) := (parseval h).symm
        _ ≤ cubeExpect (fun _ ↦ ‖h‖ ^ 2) := cubeExpect_mono fun x ↦ by
            have hx : |h x| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm h x
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
        _ = ‖f_a - g‖ ^ 2 := cubeExpect_const _
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have h1 : ‖WithLp.toLp 1 a‖ / (k : ℝ) ≤ ‖f_a - g‖ := by
    let x₀ : Ω[Fin n] := fun i ↦ if 0 ≤ a i then false else true
    have hproj : fourierLevelProj 1 h x₀ = ‖WithLp.toLp 1 a‖ := by
      classical
      rw [fourierLevelProj_def, Finset.powersetCard_one, Finset.sum_map, PiLp.norm_eq_of_L1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Function.Embedding.coeFn_mk, walshChar_singleton, Real.norm_eq_abs, hcoeff i, x₀]
      split_ifs with h0
      · rw [boolSign_false, mul_one, abs_of_nonneg h0]
      · rw [boolSign_true, mul_neg_one, abs_of_neg (lt_of_not_ge h0)]
    have hfig := ((mem_walshLowSubspace_iff).mp hh_mem).norm_fourierLevelProj_le_factorial 1
    rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      norm_eq_of_fintype instFintypeBoolCube Pi.instFintype (fourierLevelProj 1 h),
      norm_eq_of_fintype instFintypeBoolCube Pi.instFintype h] at hfig
    have hle_k : ‖WithLp.toLp 1 a‖ ≤ (k : ℝ) * ‖f_a - g‖ := by
      have h1_abs : |fourierLevelProj 1 h x₀| ≤ ‖fourierLevelProj 1 h‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fourierLevelProj 1 h) x₀
      rw [hproj, abs_of_nonneg (norm_nonneg _)] at h1_abs
      exact h1_abs.trans hfig
    exact (div_le_iff₀ hk_pos).mpr (by linarith)
  exact max_le h2 h1

private lemma oleszkiewicz_dual_upper {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (a : Fin n → ℝ) :
    let Z : Submodule ℝ (Ω[Fin n] → ℝ) := walshBandSubspace n (insert 0 (Finset.Icc 2 k))
    let f_a : Ω[Fin n] → ℝ := fun x ↦ ∑ i : Fin n, a i * σ (x i)
    Metric.infDist f_a (Z : Set (Ω[Fin n] → ℝ)) ≤
      8200 * max ‖WithLp.toLp 2 a‖ (‖WithLp.toLp 1 a‖ / (k : ℝ)) := by
  intro Z f_a
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨φ, hφ_ann, hφ_norm, hφ_eq⟩ := Z.exists_dual_eq_infDist f_a
  let δ : Ω[Fin n] → Ω[Fin n] → ℝ := fun x y ↦ if y = x then 1 else 0
  let u : Ω[Fin n] → ℝ := fun x ↦ (2 : ℝ) ^ n * φ (δ x)
  have hrep (v : Ω[Fin n] → ℝ) : v = ∑ x : Ω[Fin n], v x • δ x := by
    ext y
    rw [Finset.sum_apply]
    simp_rw [Pi.smul_apply, smul_eq_mul, δ]
    rw [Finset.sum_eq_single y (fun x _ hxy ↦ by simp [Ne.symm hxy])
      (fun hy ↦ absurd (Finset.mem_univ y) hy)]
    simp
  have hu_univ : (@Finset.univ Ω[Fin n] instFintypeBoolCube) =
      (@Finset.univ Ω[Fin n] Pi.instFintype) := by
    ext x; simp [@Finset.mem_univ _ Pi.instFintype]
  have hpair (v : Ω[Fin n] → ℝ) : φ v = cubeInner v u := by
    conv_lhs => rw [hrep v]
    rw [map_sum]
    simp_rw [map_smul, smul_eq_mul, cubeInner_def, cubeExpect_def, Fintype.card_fin,
      Finset.sum_div, hu_univ]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [u]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2n]
  have hu_norm : cubeELpNorm 1 u ≤ 1 := by
    let sgn : Ω[Fin n] → ℝ := fun x ↦ if 0 ≤ u x then 1 else -1
    have hsgn_norm : ‖sgn‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ by
        rw [Real.norm_eq_abs]; dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_eq : cubeELpNorm 1 u = cubeInner sgn u := by
      rw [cubeELpNorm_one_eq, cubeInner_def]
      congr 1; ext x; dsimp [sgn]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    rw [hsgn_eq, ← hpair sgn]
    calc φ sgn
        ≤ ‖φ sgn‖ := Real.le_norm_self _
      _ ≤ ‖φ‖ * ‖sgn‖ := φ.le_opNorm sgn
      _ ≤ 1 * 1 := mul_le_mul hφ_norm hsgn_norm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let y : Fin n → ℝ := fun i ↦ fourierCoeff u {i}
  let f_y : Ω[Fin n] → ℝ := fun x ↦ ∑ i : Fin n, y i * σ (x i)
  have hdiff_tail : u - f_y ∈ walshTailSubspace n k := by
    intro S hS
    change fourierCoeff (fun x ↦ u x - f_y x) S = 0
    rw [fourierCoeff_sub]
    by_cases hS1 : S.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS1
      rw [fourierCoeff_rademacherLin_singleton, sub_self]
    · have hband : S.card ∈ insert 0 (Finset.Icc 2 k) := by
        rcases Nat.eq_zero_or_pos S.card with h0 | hpos
        · rw [h0]; exact Finset.mem_insert_self 0 _
        · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hS⟩)
      have hu_S : fourierCoeff u S = 0 := by
        rw [fourierCoeff_def, cubeInner_comm, ← hpair (walshChar S)]
        exact hφ_ann (walshChar S) ((walshChar_mem_walshBandSubspace_iff S).mpr hband)
      rw [hu_S, fourierCoeff_rademacherLin_of_card_ne_one y hS1, sub_zero]
  have htail_le : tailInfDist n k 1 f_y ≤ 1 := by
    have heq : tailInfDist n k 1 f_y = tailInfDist n k 1 u := by
      have := tailInfDist_sub_mem (n := n) (k := k) 1 (f := u) hdiff_tail
      simpa [sub_sub_cancel] using this
    rw [heq]
    exact (tailInfDist_le_cubeELpNorm n k 1 u).trans hu_norm
  have hK_le : TauCeti.seqKFunctional 2 ⊤ (k : ℝ) y ≤ 8200 := by
    have hole := (oleszkiewicz_seqKFunctional_equiv hk y).1
    linarith
  have hinf_eq : Metric.infDist f_a (Z : Set (Ω[Fin n] → ℝ)) = dotProduct a y := by
    have hreal : (Metric.infDist f_a (Z : Set (Ω[Fin n] → ℝ)) : ℝ) = φ f_a := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hφ_eq.symm
    rw [hreal, hpair f_a, cubeInner_rademacherLin]; rfl
  rw [hinf_eq]
  by_cases hy0 : y = 0
  · rw [hy0, dotProduct_zero]
    exact mul_nonneg (by norm_num) (le_max_of_le_left (norm_nonneg _))
  · have hK_pos : 0 < TauCeti.seqKFunctional 2 ⊤ (k : ℝ) y := by
      have hne : TauCeti.seqKFunctional 2 ⊤ (k : ℝ) y ≠ 0 :=
        (TauCeti.seqKFunctional_eq_zero_iff (p₀ := 2) (p₁ := ⊤) hk_pos).not.mpr hy0
      exact lt_of_le_of_ne (TauCeti.seqKFunctional_nonneg hk_pos.le) (Ne.symm hne)
    let y' : Fin n → ℝ := (TauCeti.seqKFunctional 2 ⊤ (k : ℝ) y)⁻¹ • y
    have hy'_K : TauCeti.seqKFunctional 2 ⊤ (k : ℝ) y' ≤ 1 := by
      rw [TauCeti.seqKFunctional_smul hk_pos.le, abs_of_pos (inv_pos.mpr hK_pos),
        inv_mul_cancel₀ hK_pos.ne']
    let S : Set ℝ := {r : ℝ | ∃ z : Fin n → ℝ,
      TauCeti.seqKFunctional 2 ⊤ (k : ℝ) z ≤ 1 ∧ r = |dotProduct a z|}
    have hS_bdd : BddAbove S := by
      refine ⟨max ‖WithLp.toLp 2 a‖ (‖WithLp.toLp 1 a‖ / (k : ℝ)), ?_⟩
      rintro r ⟨z, hz, rfl⟩
      exact (TauCeti.abs_dotProduct_le_max_mul_seqKFunctional (p₀ := 2) (p₁ := ⊤) (q₀ := 2)
        (q₁ := 1) hk_pos a z).trans
          (mul_le_of_le_one_right (le_max_of_le_left (norm_nonneg _)) hz)
    have hsSup : sSup S = max ‖WithLp.toLp 2 a‖ (‖WithLp.toLp 1 a‖ / (k : ℝ)) :=
      TauCeti.sSup_abs_dotProduct_seqKFunctional_eq_max
        (p₀ := 2) (p₁ := ⊤) (q₀ := 2) (q₁ := 1) hk_pos a
    have hle_sSup := le_csSup hS_bdd ⟨y', hy'_K, rfl⟩
    rw [hsSup, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hK_pos),
      inv_mul_eq_div, div_le_iff₀ hK_pos] at hle_sSup
    calc dotProduct a y
        ≤ |dotProduct a y| := le_abs_self _
      _ ≤ max ‖WithLp.toLp 2 a‖ (‖WithLp.toLp 1 a‖ / (k : ℝ)) *
            TauCeti.seqKFunctional 2 ⊤ (k : ℝ) y := hle_sSup
      _ ≤ 8200 * max ‖WithLp.toLp 2 a‖ (‖WithLp.toLp 1 a‖ / (k : ℝ)) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hK_le (le_max_of_le_left (norm_nonneg _))

/-- **Dual Oleszkiewicz equivalence (`Remark 3`, `main.tex:404–410`)**: for every `1 ≤ k`,
`n : ℕ`, and `a : Fin n → ℝ`, letting `Z := walshBandSubspace n (insert 0 (Finset.Icc 2 k))` and
`f_a := fun x ↦ ∑ i, a i * boolSign (x i)`, the $L^\infty$ distance
`Metric.infDist f_a (Z : Set _)` is equivalent (with universal constants `1` and `8200`) to
`max ‖WithLp.toLp 2 a‖ (‖WithLp.toLp 1 a‖ / (k : ℝ))`. -/
theorem oleszkiewicz_dual_equiv {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (a : Fin n → ℝ) :
    let Z : Submodule ℝ (Ω[Fin n] → ℝ) := walshBandSubspace n (insert 0 (Finset.Icc 2 k))
    let f_a : Ω[Fin n] → ℝ := fun x ↦ ∑ i : Fin n, a i * σ (x i)
    max ‖WithLp.toLp 2 a‖ (‖WithLp.toLp 1 a‖ / (k : ℝ)) ≤
        Metric.infDist f_a (Z : Set (Ω[Fin n] → ℝ)) ∧
      Metric.infDist f_a (Z : Set (Ω[Fin n] → ℝ)) ≤
        8200 * max ‖WithLp.toLp 2 a‖ (‖WithLp.toLp 1 a‖ / (k : ℝ)) :=
  ⟨oleszkiewicz_dual_lower hk a, oleszkiewicz_dual_upper hk a⟩

end OleszkiewiczDual

/-! ### 4. Active Joint Non-Vacuity Witnesses -/

section Witnesses

/-- Active non-vacuity witness for `eq:ole` and `eq:ole0` at `k = 2, n = 4`:
for `a = ![2, 2, 1, 0]`, the Holmstedt `(2, ⊤)` minimum equals `3`, `2 ≤ tailInfDist 4 2 1 f_a`,
and both `oleszkiewicz_tailInfDist_equiv` and `oleszkiewicz_rademacherSum_equiv` hold with
strictly positive RHS and LHS. -/
theorem oleszkiewicz_fin_four_witness :
    let a : Fin 4 → ℝ := ![2, 2, 1, 0]
    let f_a : Ω[Fin 4] → ℝ := fun x ↦ ∑ i : Fin 4, a i * σ (x i)
    (Finset.univ : Finset (Fin 5)).inf' Finset.univ_nonempty (fun r ↦
        Real.sqrt (∑ i : Fin 4, if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) +
          (2 : ℝ) * (if h : (r : ℕ) < 4 then a ⟨r, h⟩ else 0)) = 3 ∧
      2 ≤ tailInfDist 4 2 1 f_a ∧
      (1 / 8200 : ℝ) * 3 ≤ tailInfDist 4 2 1 f_a ∧
      tailInfDist 4 2 1 f_a ≤ 3 ∧
      (1 / 8200 : ℝ) * 2 ≤ tailInfDist 4 2 1 (rademacherSum 4) ∧
      tailInfDist 4 2 1 (rademacherSum 4) ≤ 2 := by
  intro a f_a
  have ha : Antitone a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have ha0 : ∀ i : Fin 4, 0 ≤ a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hmin : (Finset.univ : Finset (Fin 5)).inf' Finset.univ_nonempty (fun r ↦
      Real.sqrt (∑ i : Fin 4, if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) +
        (2 : ℝ) * (if h : (r : ℕ) < 4 then a ⟨r, h⟩ else 0)) = 3 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun r _ ↦ ?_)
    · refine (Finset.inf'_le _ (Finset.mem_univ (3 : Fin 5))).trans_eq ?_
      simp only [Fin.sum_univ_four, a]
      norm_num
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · fin_cases r
      · norm_num [a]
      · simp only [Fin.sum_univ_four, a]
        norm_num
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      · simp only [Fin.sum_univ_four, a]
        norm_num
        have h2 : (2 : ℝ) ≤ Real.sqrt 8 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      · simp only [Fin.sum_univ_four, a]
        norm_num
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      · simp only [Fin.sum_univ_four, a]
        norm_num
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hf_ge : 2 ≤ tailInfDist 4 2 1 f_a := by
    have hw : walshChar ({0} : Finset (Fin 4)) ∈ walshLowSubspace 4 2 :=
      walshChar_mem_walshLowSubspace (by decide)
    have hw_ne : (walshChar ({0} : Finset (Fin 4)) : Ω[Fin 4] → ℝ) ≠ 0 := fun h ↦ by
      have h0 := congrFun h (fun _ ↦ false)
      simp [walshChar_singleton, boolSign_false] at h0
    have hw_norm : ‖(walshChar ({0} : Finset (Fin 4)) : Ω[Fin 4] → ℝ)‖ = 1 :=
      le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ by
        simpa only [Real.norm_eq_abs, abs_walshChar] using le_rfl)
        (by simpa only [Real.norm_eq_abs, abs_walshChar] using
          norm_le_pi_norm (walshChar ({0} : Finset (Fin 4)) : Ω[Fin 4] → ℝ) (fun _ ↦ false))
    have hinner : cubeInner f_a (walshChar ({0} : Finset (Fin 4))) = 2 := by
      simpa [fourierCoeff_def, a] using fourierCoeff_rademacherLin_singleton a 0
    have hdiv := abs_cubeInner_div_norm_le_tailInfDist (f := f_a) hw hw_ne
    rw [hinner, hw_norm, div_one, abs_of_pos (by norm_num)] at hdiv
    exact hdiv
  have hole := oleszkiewicz_tailInfDist_equiv (by decide : 1 ≤ 2) ha ha0
  push_cast at hole
  rw [hmin] at hole
  have hole0 := oleszkiewicz_rademacherSum_equiv (by decide : 1 ≤ 2) 4
  have hmin0 : min ((2 : ℕ) : ℝ) (Real.sqrt (4 : ℕ)) = 2 := by
    rw [Nat.cast_ofNat, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hmin0] at hole0
  exact ⟨hmin, hf_ge, hole.1, hole.2, hole0.1, hole0.2⟩

/-- Active non-vacuity witness for `Remark 3` (`oleszkiewicz_dual_equiv`) on `Fin 3 → Bool`:
testing both branches of `max ‖a‖₂ (‖a‖₁ / k)` at `(k = 2, a = ![3, 4, 0])` (`max = 5`) and
`(k = 1, a = ![1, 1, 1])` (`max = 3`). -/
theorem oleszkiewicz_dual_fin_three_witness :
    let Z₂ : Submodule ℝ (Ω[Fin 3] → ℝ) := walshBandSubspace 3 (insert 0 (Finset.Icc 2 2))
    let a₂ : Fin 3 → ℝ := ![3, 4, 0]
    let f₂ : Ω[Fin 3] → ℝ := fun x ↦ ∑ i : Fin 3, a₂ i * σ (x i)
    let Z₁ : Submodule ℝ (Ω[Fin 3] → ℝ) := walshBandSubspace 3 (insert 0 (Finset.Icc 2 1))
    let a₁ : Fin 3 → ℝ := ![1, 1, 1]
    let f₁ : Ω[Fin 3] → ℝ := fun x ↦ ∑ i : Fin 3, a₁ i * σ (x i)
    (5 ≤ Metric.infDist f₂ (Z₂ : Set (Ω[Fin 3] → ℝ)) ∧
        Metric.infDist f₂ (Z₂ : Set (Ω[Fin 3] → ℝ)) ≤ 8200 * 5) ∧
      (3 ≤ Metric.infDist f₁ (Z₁ : Set (Ω[Fin 3] → ℝ)) ∧
        Metric.infDist f₁ (Z₁ : Set (Ω[Fin 3] → ℝ)) ≤ 8200 * 3) := by
  intro Z₂ a₂ f₂ Z₁ a₁ f₁
  have h2_norm2 : ‖WithLp.toLp 2 a₂‖ = 5 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
    norm_num [a₂, Real.norm_eq_abs]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2_norm1 : ‖WithLp.toLp 1 a₂‖ = 7 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
    norm_num [a₂, Real.norm_eq_abs]
  have h2_max : max ‖WithLp.toLp 2 a₂‖ (‖WithLp.toLp 1 a₂‖ / ((2 : ℕ) : ℝ)) = 5 := by
    rw [h2_norm2, h2_norm1]; norm_num
  have h1_norm2 : ‖WithLp.toLp 2 a₁‖ = Real.sqrt 3 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
    norm_num [a₁, Real.norm_eq_abs]
  have h1_norm1 : ‖WithLp.toLp 1 a₁‖ = 3 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
    norm_num [a₁, Real.norm_eq_abs]
  have h1_max : max ‖WithLp.toLp 2 a₁‖ (‖WithLp.toLp 1 a₁‖ / ((1 : ℕ) : ℝ)) = 3 := by
    rw [h1_norm2, h1_norm1, Nat.cast_one, div_one]
    have hsqrt3 : Real.sqrt 3 ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact max_eq_right hsqrt3
  have hd2 := oleszkiewicz_dual_equiv (by decide : 1 ≤ 2) a₂
  rw [h2_max] at hd2
  have hd1 := oleszkiewicz_dual_equiv (by decide : 1 ≤ 1) a₁
  rw [h1_max] at hd1
  exact ⟨hd2, hd1⟩

end Witnesses

end BooleanFunction.WalshTail
