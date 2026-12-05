module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Aubrun, Jing Bai, "Maximal
   exponent of the Lorentz cones", arXiv:2311.18634, https://arxiv.org/abs/2311.18634, DOI:
   https://doi.org/10.5802/crmath.649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18634.Defs
public import Papers.arxiv_2311_18634.UpperBound
public import Papers.arxiv_2311_18634.ConesAndSoles
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Lower Bound Construction and Main Theorems on Maximal Exponents

This module formalizes Section 3 and Theorems 1 and 2 of Aubrun and Bai, *Maximal exponent of the
Lorentz cones* (`arXiv:2311.18634`), using standard Lean axioms only:

## Main declarations

* `parallelsMap` and `lemma_parallels`: the positive affine bijection mapping the latitude
  circle `E_{n, α}` onto `E_{n, β}` for `0 < α < β < π / 2`.
* `lemma_gram_matrix1_counterexample_one` and `lemma_gram_matrix1`: disproof of the literal
  latitude-circle Gram matrix realization at `n = 1` and the sharp repair for `2 ≤ n`.
* `lemma_gram_matrix2`: orthogonal equivalence of equal-distance configurations on `S^{n - 1}`.
* `gramMatrix`, `gramMatrix_posDef`, and `lemma_yn_add_one`: construction of the extremal
  `B_n`-primitive affine map with primitivity index `n + 1`.
* `exists_unitBall_primitive_index_eq` and `theorem_affine`: `γ_aff(B_n) = n + 1` for `n ≥ 1`.
* `theorem_main` and `maximalExponent_lorentzCone`: `γ(L_n) = n` for `n ≥ 1`.

## Source correspondence

* Section 3 (`section:lowerbound`, `main.tex:272-382`): Lemma 5 (`lemma:parallels`,
  `main.tex:280-289`), Lemma 6 (`lemma:gram-matrix1`, `main.tex:302-305`), Lemma 7
  (`lemma:gram-matrix2`, `main.tex:314-320`), Figure 1 (`fig3.png`, `main.tex:337-344`), and
  Lemma 8 (`lemma:yn+1`, `main.tex:359-361`), together with Theorem 2 (`theorem:affine`,
  `main.tex:182-184`) and Theorem 1 (`theorem:main`, `main.tex:121-123`).

## Formalization Notes

* Lemma 6 (`lemma:gram-matrix1`, `main.tex:302-305`) does not hold at `n = 1` because `E_{1, α}`
  is empty for `α ∈ (0, π / 2)`. Formalized by `lemma_gram_matrix1_counterexample_one` (`n = 1`)
  and `lemma_gram_matrix1` (`2 ≤ n`), with `n = 1` handled directly in `theorem_affine` and
  `theorem_main`.
-/

namespace Papers.arxiv_2311_18634

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace MatrixOrder

/-! ### Mapping circles of latitude (`parallelsMap` and `lemma_parallels`) -/

/-- The affine map sending the latitude circle `E_{n, α}` onto `E_{n, β}`. -/
def parallelsMap (n : ℕ) (α β : ℝ) :
    EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x :=
    let lam := Real.cos β / Real.cos α
    let mu := Real.tan α / Real.tan β
    let shift := √((1 - lam ^ 2) * (1 - mu ^ 2))
    WithLp.toLp 2 (fun i : Fin n ↦
      if i.val + 1 < n then lam * x i else lam * mu * x i + shift)
  linear :=
    { toFun := fun v ↦
        let lam := Real.cos β / Real.cos α
        let mu := Real.tan α / Real.tan β
        WithLp.toLp 2 (fun i : Fin n ↦
          if i.val + 1 < n then lam * v i else lam * mu * v i)
      map_add' := fun u v ↦ by
        ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c v ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  map_vadd' := fun x v ↦ by
    ext i
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply]
    split_ifs <;> ring

lemma parallelsMap_def (n : ℕ) (α β : ℝ) :
    (parallelsMap n α β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun x ↦
        let lam := Real.cos β / Real.cos α
        let mu := Real.tan α / Real.tan β
        let shift := √((1 - lam ^ 2) * (1 - mu ^ 2))
        WithLp.toLp 2 (fun i : Fin n ↦
          if i.val + 1 < n then lam * x i else lam * mu * x i + shift) := by
  rfl

@[simp]
lemma parallelsMap_apply (n : ℕ) (α β : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (parallelsMap n α β x) i =
      if i.val + 1 < n then (Real.cos β / Real.cos α) * x i
      else (Real.cos β / Real.cos α) * (Real.tan α / Real.tan β) * x i +
        √((1 - (Real.cos β / Real.cos α) ^ 2) * (1 - (Real.tan α / Real.tan β) ^ 2)) := by
  rfl

lemma parallelsMap_succ_castSucc {m : ℕ} (α β : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1)))
    (i : Fin m) :
    (parallelsMap (m + 1) α β x) i.castSucc = (Real.cos β / Real.cos α) * x i.castSucc := by
  rw [parallelsMap_apply]
  have hi : i.castSucc.val + 1 < m + 1 := by simp [i.isLt]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]

lemma parallelsMap_succ_last {m : ℕ} (α β : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (parallelsMap (m + 1) α β x) (Fin.last m) =
      (Real.cos β / Real.cos α) * (Real.tan α / Real.tan β) * x (Fin.last m) +
        √((1 - (Real.cos β / Real.cos α) ^ 2) * (1 - (Real.tan α / Real.tan β) ^ 2)) := by
  rw [parallelsMap_apply]
  have hlast : ¬ ((Fin.last m).val + 1 < m + 1) := by simp
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlast)]

private lemma parallels_trig_data {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < Real.pi / 2) :
    let lam := Real.cos β / Real.cos α
    let mu := Real.tan α / Real.tan β
    let s := (Real.sin β ^ 2 - Real.sin α ^ 2) / (Real.cos α ^ 2 * Real.sin β)
    0 < lam ∧ lam < 1 ∧ 0 < mu ∧ mu < 1 ∧
      √((1 - lam ^ 2) * (1 - mu ^ 2)) = s ∧
      lam * mu * Real.sin α + s = Real.sin β := by
  intro lam mu s
  have hcosα_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcosβ_pos : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ⟩
  have hcos_lt : Real.cos β < Real.cos α :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hα.le hβ.le hαβ
  have hsinα_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hsinβ_pos : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi (hα.trans hαβ) (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin α < Real.sin β :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hβ.le hαβ
  have htanα_pos : 0 < Real.tan α :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hα (hαβ.trans hβ)
  have htanβ_pos : 0 < Real.tan β :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (hα.trans hαβ) hβ
  have htan_lt : Real.tan α < Real.tan β :=
    Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hα.le hβ hαβ
  have hlam_pos : 0 < lam := div_pos hcosβ_pos hcosα_pos
  have hlam_lt : lam < 1 := (div_lt_one hcosα_pos).mpr hcos_lt
  have hmu_pos : 0 < mu := div_pos htanα_pos htanβ_pos
  have hmu_lt : mu < 1 := (div_lt_one htanβ_pos).mpr htan_lt
  have hs_nonneg : 0 ≤ s := by
    refine div_nonneg ?_ (mul_nonneg (sq_nonneg _) hsinβ_pos.le)
    nlinarith
  have hsq_eq : (1 - lam ^ 2) * (1 - mu ^ 2) = s ^ 2 := by
    dsimp [lam, mu, s]
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hcosα_pos.ne', hcosβ_pos.ne', hsinβ_pos.ne']
    rw [Real.cos_sq', Real.cos_sq']
    ring
  have hsqrt : √((1 - lam ^ 2) * (1 - mu ^ 2)) = s := by
    rw [hsq_eq, Real.sqrt_sq hs_nonneg]
  have hsin_eq : lam * mu * Real.sin α + s = Real.sin β := by
    dsimp [lam, mu, s]
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hcosα_pos.ne', hcosβ_pos.ne', hsinβ_pos.ne']
    rw [Real.cos_sq', Real.cos_sq']
    ring
  exact ⟨hlam_pos, hlam_lt, hmu_pos, hmu_lt, hsqrt, hsin_eq⟩

private lemma parallelsMap_norm_identity {m : ℕ} {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hβ : β < Real.pi / 2)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    let lam := Real.cos β / Real.cos α
    let mu := Real.tan α / Real.tan β
    1 - ‖parallelsMap (m + 1) α β x‖ ^ 2 =
      lam ^ 2 * (1 - ‖x‖ ^ 2) +
        lam ^ 2 * (1 - mu ^ 2) * (x (Fin.last m) - Real.sin α) ^ 2 := by
  intro lam mu
  obtain ⟨_, _, _, _, hsqrt, _⟩ := parallels_trig_data hα hαβ hβ
  have hcosα_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcosβ_pos : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ⟩
  have hsinβ_pos : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi (hα.trans hαβ) (by linarith [Real.pi_pos])
  set r2 : ℝ := ∑ i : Fin m, (x i.castSucc) ^ 2
  set z : ℝ := x (Fin.last m)
  have hx_sq : ‖x‖ ^ 2 = r2 + z ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp [r2, z, Real.norm_eq_abs, sq_abs]
  have hψ_sq : ‖parallelsMap (m + 1) α β x‖ ^ 2 =
      lam ^ 2 * r2 + (lam * mu * z + √((1 - lam ^ 2) * (1 - mu ^ 2))) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Real.norm_eq_abs, sq_abs, parallelsMap_succ_castSucc, parallelsMap_succ_last]
    have hsum : (∑ i : Fin m, (lam * x i.castSucc) ^ 2) = lam ^ 2 * r2 := by
      simp_rw [mul_pow, ← Finset.mul_sum]; rfl
    rw [hsum]
  rw [hψ_sq, hx_sq, hsqrt]
  dsimp [lam, mu]
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  field_simp [hcosα_pos.ne', hcosβ_pos.ne', hsinβ_pos.ne']
  have hcos_a4 : Real.cos α ^ 4 = (1 - Real.sin α ^ 2) ^ 2 := by
    rw [show Real.cos α ^ 4 = (Real.cos α ^ 2) ^ 2 by ring, Real.cos_sq']
  rw [hcos_a4, Real.cos_sq', Real.cos_sq']
  ring

/-- For `1 ≤ n` and `0 < α < β < π / 2`, `parallelsMap n α β` is a `B_n`-positive affine
bijection sending `E_{n, α}` onto `E_{n, β}`, scaling distances on `E_{n, α}` by
`cos β / cos α`, and satisfying `Ψ(x) ∈ S^{n-1} → x ∈ E_{n, α}` for `x ∈ B_n`. -/
theorem lemma_parallels {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hβ : β < Real.pi / 2) :
    let Ψ := parallelsMap n α β
    (IsAffinePositive (unitBall n) Ψ ∧ Function.Bijective Ψ) ∧
    (∀ x ∈ latitudeCircle n α, Ψ x ∈ latitudeCircle n β) ∧
    (∀ x ∈ latitudeCircle n α, ∀ y ∈ latitudeCircle n α,
      ‖Ψ x - Ψ y‖ = (Real.cos β / Real.cos α) * ‖x - y‖) ∧
    (∀ x ∈ unitBall n, Ψ x ∈ unitSphere n → x ∈ latitudeCircle n α) := by
  cases n with
  | zero => omega
  | succ m =>
    intro Ψ
    obtain ⟨hlam_pos, _, hmu_pos, hmu_lt, hsqrt, hsin_eq⟩ := parallels_trig_data hα hαβ hβ
    set lam := Real.cos β / Real.cos α
    set mu := Real.tan α / Real.tan β
    set shift := √((1 - lam ^ 2) * (1 - mu ^ 2))
    have hpos : IsAffinePositive (unitBall (m + 1)) Ψ := by
      rw [isAffinePositive_iff]
      intro x hx
      rw [mem_unitBall_iff] at hx ⊢
      have hid := parallelsMap_norm_identity hα hαβ hβ x
      have h1 : 0 ≤ lam ^ 2 * (1 - ‖x‖ ^ 2) :=
        mul_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg x])
      have h2 : 0 ≤ lam ^ 2 * (1 - mu ^ 2) * (x (Fin.last m) - Real.sin α) ^ 2 :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [hmu_pos, hmu_lt])) (sq_nonneg _)
      have hsq : ‖Ψ x‖ ^ 2 ≤ 1 := by linarith
      nlinarith [norm_nonneg (Ψ x)]
    have hbij : Function.Bijective Ψ := by
      let invFun : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) := fun y ↦
        WithLp.toLp 2 (fun i : Fin (m + 1) ↦
          if i.val + 1 < m + 1 then lam⁻¹ * y i else (lam * mu)⁻¹ * (y i - shift))
      have hlam_eq : Real.cos β / Real.cos α = lam := rfl
      have hmu_eq : Real.tan α / Real.tan β = mu := rfl
      have hshift_eq : √((1 - lam ^ 2) * (1 - mu ^ 2)) = shift := rfl
      refine Function.bijective_iff_has_inverse.mpr ⟨invFun, fun x ↦ ?_, fun y ↦ ?_⟩
      · ext i
        simp only [invFun]
        rw [parallelsMap_apply, hlam_eq, hmu_eq, hshift_eq]
        split_ifs
        · field_simp [hlam_pos.ne']
        · field_simp [hlam_pos.ne', hmu_pos.ne']; ring
      · ext i
        rw [parallelsMap_apply, hlam_eq, hmu_eq, hshift_eq]
        simp only [invFun]
        split_ifs
        · field_simp [hlam_pos.ne']
        · field_simp [hlam_pos.ne', hmu_pos.ne']; ring
    have hlat : ∀ x ∈ latitudeCircle (m + 1) α, Ψ x ∈ latitudeCircle (m + 1) β := by
      intro x hx
      rw [mem_latitudeCircle_succ_iff] at hx ⊢
      rw [mem_unitSphere_iff] at hx ⊢
      have hid := parallelsMap_norm_identity hα hαβ hβ x
      dsimp only at hid
      rw [hx.1, hx.2] at hid
      have hnorm : ‖Ψ x‖ ^ 2 = 1 := by linarith
      refine ⟨by nlinarith [norm_nonneg (Ψ x)], ?_⟩
      dsimp only [shift, lam, mu] at hsqrt
      dsimp only [Ψ]
      rw [parallelsMap_succ_last, hx.2, hsqrt]
      exact hsin_eq
    have hdist : ∀ x ∈ latitudeCircle (m + 1) α, ∀ y ∈ latitudeCircle (m + 1) α,
        ‖Ψ x - Ψ y‖ = lam * ‖x - y‖ := by
      intro x hx y hy
      rw [mem_latitudeCircle_succ_iff] at hx hy
      have hdiff : Ψ x - Ψ y = lam • (x - y) := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · dsimp only [Ψ]
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, parallelsMap_succ_last,
            hx.2, hy.2, sub_self, mul_zero]
        · dsimp only [Ψ]
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, parallelsMap_succ_castSucc]
          ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg hlam_pos.le]
    have hpre : ∀ x ∈ unitBall (m + 1), Ψ x ∈ unitSphere (m + 1) →
        x ∈ latitudeCircle (m + 1) α := by
      intro x hxB hxS
      rw [mem_unitBall_iff] at hxB
      rw [mem_unitSphere_iff] at hxS
      rw [mem_latitudeCircle_succ_iff, mem_unitSphere_iff]
      have hid := parallelsMap_norm_identity hα hαβ hβ x
      rw [hxS, one_pow, sub_self] at hid
      have h1 : 0 ≤ lam ^ 2 * (1 - ‖x‖ ^ 2) :=
        mul_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg x])
      have h2 : 0 ≤ lam ^ 2 * (1 - mu ^ 2) * (x (Fin.last m) - Real.sin α) ^ 2 :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [hmu_pos, hmu_lt])) (sq_nonneg _)
      have hz1 : lam ^ 2 * (1 - ‖x‖ ^ 2) = 0 := by linarith
      have hz2 : lam ^ 2 * (1 - mu ^ 2) * (x (Fin.last m) - Real.sin α) ^ 2 = 0 := by linarith
      have hlam_sq_ne : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam_pos.ne'
      have hmu_sq_ne : lam ^ 2 * (1 - mu ^ 2) ≠ 0 :=
        mul_ne_zero hlam_sq_ne (by nlinarith [hmu_pos, hmu_lt])
      have hnorm : ‖x‖ ^ 2 = 1 := by
        have := (mul_eq_zero.mp hz1).resolve_left hlam_sq_ne
        linarith
      have hlast : x (Fin.last m) = Real.sin α := by
        have := (mul_eq_zero.mp hz2).resolve_left hmu_sq_ne
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
      exact ⟨by nlinarith [norm_nonneg x], hlast⟩
    exact ⟨⟨hpos, hbij⟩, hlat, hdist, hpre⟩

/-! ### Realization on a latitude circle (`n = 1` counterexample and `2 ≤ n` repair) -/

/-- Counterexample at `n = 1` to realizing arbitrary positive definite unit-diagonal Gram
matrices on latitude circles: the `1 × 1` identity matrix is positive definite with unit diagonal,
yet `E_{1, α}` is empty for every `α ∈ (0, π / 2)`. -/
theorem lemma_gram_matrix1_counterexample_one :
    ∃ A : Matrix (Fin 1) (Fin 1) ℝ,
      A.PosDef ∧ (∀ i : Fin 1, A i i = 1) ∧
        ¬ ∃ α : ℝ, 0 < α ∧ α < Real.pi / 2 ∧
          ∃ x : Fin 1 → EuclideanSpace ℝ (Fin 1),
            (∀ i, x i ∈ latitudeCircle 1 α) ∧ ∀ i j, A i j = ⟪x i, x j⟫_ℝ := by
  refine ⟨1, Matrix.PosDef.one, fun i ↦ by simp, ?_⟩
  rintro ⟨α, hα0, hαpi, x, hx, _⟩
  have hx0 := hx 0
  rw [mem_latitudeCircle_succ_iff, mem_unitSphere_iff] at hx0
  have hlast0 : Fin.last 0 = (0 : Fin 1) := rfl
  rw [hlast0] at hx0
  have hnorm : ‖x 0‖ = |x 0 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin α < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hαpi
  have hval : |Real.sin α| = 1 := by rw [← hx0.2, ← hnorm, hx0.1]
  rw [abs_of_pos hsin_pos] at hval
  linarith

/-- For `2 ≤ n`, any `n × n` real positive definite matrix with `1`s on the diagonal is the Gram
matrix of `n` vectors on some latitude circle `E_{n, α}` with `0 < α < π / 2`. -/
theorem lemma_gram_matrix1 {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hdiag : ∀ i : Fin n, A i i = 1) :
    ∃ α : ℝ, 0 < α ∧ α < Real.pi / 2 ∧
      ∃ x : Fin n → EuclideanSpace ℝ (Fin n),
        (∀ i, x i ∈ latitudeCircle n α) ∧ ∀ i j, A i j = ⟪x i, x j⟫_ℝ := by
  classical
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A
  have hsq : S * S.transpose = A := hA.posSemidef.sqrt_mul_transpose_sqrt
  let y : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (S i)
  have hy_inner : ∀ i j : Fin n, ⟪y i, y j⟫_ℝ = A i j := fun i j ↦ by
    have hmul : (S * S.transpose) i j = ∑ k : Fin n, S i k * S j k := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← hsq, hmul]
    simp only [y, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hy_gram : Matrix.gram ℝ y = A := by
    ext i j; simp [Matrix.gram_apply, hy_inner]
  have hy_li : LinearIndependent ℝ y :=
    Matrix.linearIndependent_of_posDef_gram (hy_gram ▸ hA)
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    basisOfLinearIndependentOfCardEqFinrank hy_li (by simp)
  let φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := b.constr ℝ (fun _ ↦ (1 : ℝ))
  let f : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := φ.toContinuousLinearMap
  let w : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
  have hw_inner : ∀ i : Fin n, ⟪w, y i⟫_ℝ = 1 := fun i ↦ by
    have hf : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) w) (y i) = f (y i) := by
      rw [LinearIsometryEquiv.apply_symm_apply]
    have h1 : ⟪w, y i⟫_ℝ = f (y i) := hf
    rw [h1]
    change φ (y i) = 1
    have hbi : y i = b i := by simp [b]
    rw [hbi]
    exact b.constr_basis ℝ _ i
  have hw_ne : w ≠ 0 := by
    intro h0
    have h1 := hw_inner ⟨0, by omega⟩
    rw [h0, inner_zero_left] at h1
    exact zero_ne_one h1
  have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  set u : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  set s : ℝ := ‖w‖⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hwn_pos
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le, inv_mul_cancel₀ hwn_pos.ne']
  have huy : ∀ i : Fin n, ⟪u, y i⟫_ℝ = s := fun i ↦ by
    rw [inner_smul_left, conj_trivial, hw_inner i, mul_one]
  have hy_norm : ∀ i : Fin n, ‖y i‖ = 1 := fun i ↦ by
    have hsq1 : ‖y i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hy_inner i i, hdiag i]
    nlinarith [norm_nonneg (y i)]
  have hs_le : s ≤ 1 := by
    have hcs := real_inner_le_norm u (y ⟨0, by omega⟩)
    rw [huy ⟨0, by omega⟩, hu_norm, hy_norm ⟨0, by omega⟩, mul_one] at hcs
    exact hcs
  have hs_lt : s < 1 := by
    refine lt_of_le_of_ne hs_le fun heq ↦ ?_
    have hy_eq : ∀ i : Fin n, y i = u := fun i ↦ by
      have hsq0 : ‖u - y i‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hu_norm, hy_norm i, huy i, heq]
        ring
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm
    have hinj := hy_li.injective (hy_eq ⟨0, by omega⟩ ▸ (hy_eq ⟨1, by omega⟩).symm)
    exact absurd (congrArg Fin.val hinj) (by norm_num)
  set α : ℝ := Real.arcsin s
  have hα0 : 0 < α := Real.arcsin_pos.mpr hs_pos
  have hαpi : α < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hs_lt
  have hsin_α : Real.sin α = s := Real.sin_arcsin (by linarith) hs_lt.le
  let eLast : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)
  have he_norm : ‖eLast‖ = 1 := by simp [eLast]
  let Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Submodule.reflection (ℝ ∙ (u - eLast))ᗮ
  have hQu : Q u = eLast := Submodule.reflection_sub (by rw [hu_norm, he_norm])
  let x : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ Q (y i)
  refine ⟨α, hα0, hαpi, x, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [mem_latitudeCircle_iff, mem_unitSphere_iff, dite_eq_left (by omega)]
    refine ⟨by simp [x, hy_norm i], ?_⟩
    have hcoord : (x i) ⟨n - 1, by omega⟩ = ⟪eLast, x i⟫_ℝ := by
      simp [eLast, EuclideanSpace.inner_single_left]
    rw [hcoord, ← hQu]
    change ⟪Q u, Q (y i)⟫_ℝ = Real.sin α
    rw [Q.inner_map_map, huy i, hsin_α]
  · change A i j = ⟪Q (y i), Q (y j)⟫_ℝ
    rw [Q.inner_map_map, hy_inner i j]

/-! ### Orthogonal equivalence of sphere configurations (`lemma_gram_matrix2`) -/

/-- Two `k`-tuples of points on `S^{n-1}` are related by an orthogonal transformation `R ∈ O(n)`
if and only if they have the same pairwise distances. -/
theorem lemma_gram_matrix2 {n k : ℕ}
    {x y : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i, x i ∈ unitSphere n) (hy : ∀ i, y i ∈ unitSphere n) :
    (∃ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ i, R (x i) = y i) ↔
      ∀ i j, ‖x i - x j‖ = ‖y i - y j‖ := by
  classical
  constructor
  · rintro ⟨R, hR⟩ i j
    rw [← hR i, ← hR j, ← map_sub, R.norm_map]
  · intro hdist
    have hinner : ∀ i j : Fin k, ⟪x i, x j⟫_ℝ = ⟪y i, y j⟫_ℝ := fun i j ↦ by
      have hxi : ‖x i‖ = 1 := mem_unitSphere_iff.mp (hx i)
      have hxj : ‖x j‖ = 1 := mem_unitSphere_iff.mp (hx j)
      have hyi : ‖y i‖ = 1 := mem_unitSphere_iff.mp (hy i)
      have hyj : ‖y j‖ = 1 := mem_unitSphere_iff.mp (hy j)
      have hsq : ‖x i - x j‖ ^ 2 = ‖y i - y j‖ ^ 2 := by rw [hdist i j]
      rw [norm_sub_sq_real, norm_sub_sq_real, hxi, hxj, hyi, hyj] at hsq
      linarith
    have hnorm_sum : ∀ c : Fin k → ℝ, ‖∑ i, c i • y i‖ = ‖∑ i, c i • x i‖ := fun c ↦ by
      have hsq : ‖∑ i, c i • y i‖ ^ 2 = ‖∑ i, c i • x i‖ ^ 2 := by
        simp only [← real_inner_self_eq_norm_sq, inner_sum, sum_inner, inner_smul_left,
          inner_smul_right, conj_trivial]
        simp_rw [Finset.mul_sum, hinner]
      nlinarith [norm_nonneg (∑ i, c i • y i), norm_nonneg (∑ i, c i • x i)]
    have hwd : ∀ c₁ c₂ : Fin k → ℝ,
        ∑ i, c₁ i • x i = ∑ i, c₂ i • x i → ∑ i, c₁ i • y i = ∑ i, c₂ i • y i := by
      intro c₁ c₂ heq
      have hdiff_x : ∑ i, (c₁ i - c₂ i) • x i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, heq, sub_self]
      have hdiff_y : ‖∑ i, (c₁ i - c₂ i) • y i‖ = 0 := by
        rw [hnorm_sum, hdiff_x, norm_zero]
      have h0 : ∑ i, (c₁ i - c₂ i) • y i = 0 := norm_eq_zero.mp hdiff_y
      simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] at h0
      exact h0
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range x)
    have hcoeff : ∀ v : S, ∃ c : Fin k → ℝ, ∑ i, c i • x i = v := fun v ↦ by
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp v.2
      exact ⟨c, by simpa [Finsupp.sum_fintype] using hc⟩
    let chooseC : S → (Fin k → ℝ) := fun v ↦ Classical.choose (hcoeff v)
    have hchooseC : ∀ v : S, ∑ i, chooseC v i • x i = v := fun v ↦
      Classical.choose_spec (hcoeff v)
    let Lmap : S → EuclideanSpace ℝ (Fin n) := fun v ↦ ∑ i, chooseC v i • y i
    have hL_eq : ∀ (v : S) (c : Fin k → ℝ), ∑ i, c i • x i = v → Lmap v = ∑ i, c i • y i :=
      fun v c hc ↦ hwd (chooseC v) c ((hchooseC v).trans hc.symm)
    let L : S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := Lmap
        map_add' := fun u v ↦ by
          have hsum : ∑ i, (chooseC u i + chooseC v i) • x i = (u + v : S) := by
            simp only [add_smul, Finset.sum_add_distrib, hchooseC u, hchooseC v, Submodule.coe_add]
          rw [hL_eq (u + v) (fun i ↦ chooseC u i + chooseC v i) hsum]
          simp only [Lmap, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by
          have hsmul : ∑ i, (r * chooseC v i) • x i = ((r • v : S) : _) := by
            simp only [mul_smul, ← Finset.smul_sum, hchooseC v, SetLike.val_smul]
          rw [hL_eq (r • v) (fun i ↦ r * chooseC v i) hsmul]
          simp only [RingHom.id_apply, Lmap, mul_smul, ← Finset.smul_sum]
        norm_map' := fun v ↦ by
          change ‖∑ i, chooseC v i • y i‖ = ‖(v : EuclideanSpace ℝ (Fin n))‖
          rw [hnorm_sum, hchooseC v] }
    let R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      L.extend.toLinearIsometryEquiv rfl
    refine ⟨R, fun i ↦ ?_⟩
    let xi : S := ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hRxi : R (x i) = L xi := by
      change L.extend (xi : EuclideanSpace ℝ (Fin n)) = L xi
      exact L.extend_apply xi
    rw [hRxi]
    refine hL_eq xi (Pi.single i 1) ?_ |>.trans ?_
    · simp [xi]
    · simp

/-! ### Extremal Gram matrix, positive definiteness, and preimage non-containment -/

/-- The `n × n` symmetric matrix with `1` on the diagonal and `1 - c ^ (min i j + 1)` off the
diagonal. -/
def gramMatrix (n : ℕ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 1 - c ^ (min i.val j.val + 1)

lemma gramMatrix_def (n : ℕ) (c : ℝ) :
    gramMatrix n c =
      Matrix.of fun i j ↦ if i = j then 1 else 1 - c ^ (min i.val j.val + 1) := by
  rfl

@[simp]
lemma gramMatrix_apply (n : ℕ) (c : ℝ) (i j : Fin n) :
    gramMatrix n c i j = if i = j then 1 else 1 - c ^ (min i.val j.val + 1) := by
  rfl

private lemma posDef_of_symm_diag_dominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hdom : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| < M i i) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hM) ?_
  intro x hx
  simp only [star_trivial, dotProduct, Matrix.mulVec]
  have hsplit : ∑ i : ι, x i * ∑ j : ι, M i j * x j =
      ∑ i : ι, M i i * (x i) ^ 2 +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, M i j * x i * x j := by
    have hrow : ∀ i : ι, x i * ∑ j : ι, M i j * x j =
        M i i * (x i) ^ 2 + ∑ j ∈ Finset.univ.erase i, M i j * x i * x j := fun i ↦ by
      rw [← Finset.add_sum_erase (Finset.univ) (fun j ↦ M i j * x j) (Finset.mem_univ i),
        mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrow, Finset.sum_add_distrib]
  have hoff : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j * x i * x j| ≤
      ∑ i : ι, (x i) ^ 2 * ∑ j ∈ Finset.univ.erase i, |M i j| := by
    have hpt : ∀ i j : ι,
        |M i j * x i * x j| ≤ |M i j| * (x i) ^ 2 / 2 + |M i j| * (x j) ^ 2 / 2 :=
      fun i j ↦ by
        rw [abs_mul, abs_mul, mul_assoc]
        have hsq : |x i| * |x j| ≤ ((x i) ^ 2 + (x j) ^ 2) / 2 := by
          nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
        calc |M i j| * (|x i| * |x j|)
            ≤ |M i j| * (((x i) ^ 2 + (x j) ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
          _ = |M i j| * (x i) ^ 2 / 2 + |M i j| * (x j) ^ 2 / 2 := by ring
    calc ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j * x i * x j|
        ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
            (|M i j| * (x i) ^ 2 / 2 + |M i j| * (x j) ^ 2 / 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      _ = (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| * (x i) ^ 2 / 2) +
            (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| * (x j) ^ 2 / 2) := by
          simp_rw [Finset.sum_add_distrib]
      _ = ∑ i : ι, (x i) ^ 2 * ∑ j ∈ Finset.univ.erase i, |M i j| := by
          have hs1 : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| * (x i) ^ 2 / 2 =
              (1 / 2 : ℝ) * ∑ i : ι, (x i) ^ 2 * ∑ j ∈ Finset.univ.erase i, |M i j| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [div_eq_mul_inv, ← Finset.sum_mul]
            ring
          have hs2 : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| * (x j) ^ 2 / 2 =
              (1 / 2 : ℝ) * ∑ i : ι, (x i) ^ 2 * ∑ j ∈ Finset.univ.erase i, |M i j| := by
            have hswap : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| * (x j) ^ 2 / 2 =
                ∑ j : ι, ∑ i ∈ Finset.univ.erase j, |M j i| * (x j) ^ 2 / 2 := by
              have h1 : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| * (x j) ^ 2 / 2 =
                  (∑ j : ι, |M i j| * (x j) ^ 2 / 2) - |M i i| * (x i) ^ 2 / 2 := fun i ↦
                Finset.sum_erase_eq_sub (Finset.mem_univ i)
              have h2 : ∀ j : ι, ∑ i ∈ Finset.univ.erase j, |M j i| * (x j) ^ 2 / 2 =
                  (∑ i : ι, |M i j| * (x j) ^ 2 / 2) - |M j j| * (x j) ^ 2 / 2 := fun j ↦ by
                rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]
                congr 1
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hM.apply j i]
              simp_rw [h1, h2, Finset.sum_sub_distrib]
              rw [Finset.sum_comm]
            rw [hswap, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [div_eq_mul_inv, ← Finset.sum_mul]
            ring
          linarith
  have hneg : -(∑ i : ι, (x i) ^ 2 * ∑ j ∈ Finset.univ.erase i, |M i j|) ≤
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, M i j * x i * x j := by
    have habs : |∑ i : ι, ∑ j ∈ Finset.univ.erase i, M i j * x i * x j| ≤
        ∑ i : ι, (x i) ^ 2 * ∑ j ∈ Finset.univ.erase i, |M i j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _).trans hoff
    exact (abs_le.mp habs).1
  have hlb : ∑ i : ι, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2 ≤
      ∑ i : ι, x i * ∑ j : ι, M i j * x j := by
    rw [hsplit]
    have heq : ∑ i : ι, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2 =
        ∑ i : ι, M i i * (x i) ^ 2 -
          ∑ i : ι, (x i) ^ 2 * ∑ j ∈ Finset.univ.erase i, |M i j| := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    linarith
  have hne : ∃ i : ι, x i ≠ 0 := by
    by_contra h0; push Not at h0; exact hx (funext h0)
  obtain ⟨i₀, hi₀⟩ := hne
  have hsum_pos : 0 < ∑ i : ι, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2 := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (sub_nonneg.mpr (hdom i).le) (sq_nonneg _)
    · exact mul_pos (sub_pos.mpr (hdom i₀)) (sq_pos_of_ne_zero hi₀)
  exact lt_of_lt_of_le hsum_pos hlb

/-- For `2 ≤ n` and `c = 1 - 1 / (2 * n^2)`, we have `0 < c < 1` and `gramMatrix n c` is positive
definite. -/
theorem gramMatrix_posDef {n : ℕ} (hn : 2 ≤ n) :
    let c : ℝ := 1 - 1 / (2 * (n : ℝ) ^ 2)
    0 < c ∧ c < 1 ∧ (gramMatrix n c).PosDef := by
  intro c
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 0 < c := by
    dsimp [c]
    have : (1 : ℝ) < 2 * (n : ℝ) ^ 2 := by nlinarith
    rw [sub_pos, div_lt_one (by positivity)]
    exact this
  have hc1 : c < 1 := by
    dsimp [c]
    linarith [show (0 : ℝ) < 1 / (2 * (n : ℝ) ^ 2) by positivity]
  have hsymm : (gramMatrix n c).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, gramMatrix_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [min_comm]
  have hbern : 1 - c ^ n ≤ (n : ℝ) * (1 - c) := by
    have hgeom : (1 - c) * ∑ k ∈ Finset.range n, c ^ k = 1 - c ^ n := by
      linarith [geom_sum_mul c n]
    have hsum : ∑ k ∈ Finset.range n, c ^ k ≤ (n : ℝ) := by
      calc ∑ k ∈ Finset.range n, c ^ k
          ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hc0.le hc1.le
        _ = (n : ℝ) := by simp
    rw [← hgeom]
    nlinarith [mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ 1 - c)]
  have hdom : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |gramMatrix n c i j| <
      gramMatrix n c i i := fun i ↦ by
    rw [gramMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hterm : ∀ j ∈ Finset.univ.erase i, |gramMatrix n c i j| ≤ 1 / (2 * (n : ℝ)) := by
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [gramMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      have hpow_le : c ^ n ≤ c ^ (min i.val j.val + 1) := by
        refine pow_le_pow_of_le_one hc0.le hc1.le ?_
        omega
      have hpow_one : c ^ (min i.val j.val + 1) ≤ 1 := pow_le_one₀ hc0.le hc1.le
      rw [abs_of_nonneg (sub_nonneg.mpr hpow_one)]
      have h1mc : (n : ℝ) * (1 - c) = 1 / (2 * (n : ℝ)) := by
        dsimp [c]; field_simp [hn_pos.ne']; ring
      linarith
    have hcard : (Finset.univ.erase i).card ≤ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    calc ∑ j ∈ Finset.univ.erase i, |gramMatrix n c i j|
        ≤ ∑ _j ∈ Finset.univ.erase i, (1 / (2 * (n : ℝ))) := Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase i).card : ℝ) * (1 / (2 * (n : ℝ))) := by simp
      _ ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) := by
          gcongr
          exact_mod_cast hcard.trans (Nat.sub_le n 1)
      _ = 1 / 2 := by field_simp [hn_pos.ne']
      _ < 1 := by norm_num
  exact ⟨hc0, hc1, posDef_of_symm_diag_dominant hsymm hdom⟩

/-- For `2 ≤ n` and `0 < α < β < π / 2`, given linearly independent `x_0, …, x_{n-1} ∈ E_{n, α}`
and an orthogonal map `R` sending `(parallelsMap n α β)(x_i)` to `x_{i+1}`, any preimage `x₀` of
`x_0` under `R ∘ parallelsMap n α β` lies outside `unitBall n`. -/
theorem lemma_yn_add_one {n : ℕ} (hn : 2 ≤ n) {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hβ : β < Real.pi / 2)
    {x : Fin n → EuclideanSpace ℝ (Fin n)}
    (hx_li : LinearIndependent ℝ x) (hx_lat : ∀ i, x i ∈ latitudeCircle n α)
    {R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hR : ∀ i : Fin (n - 1),
      R (parallelsMap n α β (x ⟨i.val, by omega⟩)) = x ⟨i.val + 1, by omega⟩)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : R (parallelsMap n α β x₀) = x ⟨0, by omega⟩) :
    x₀ ∉ unitBall n := by
  intro hx₀B
  obtain ⟨_, hlat, _, hpre⟩ := lemma_parallels (by omega : 1 ≤ n) hα hαβ hβ
  set y₀ : EuclideanSpace ℝ (Fin n) := parallelsMap n α β x₀
  have hy₀S : y₀ ∈ unitSphere n := by
    rw [mem_unitSphere_iff, ← R.norm_map, hx₀]
    exact mem_unitSphere_iff.mp (mem_latitudeCircle_iff.mp (hx_lat ⟨0, by omega⟩)).1
  have hx₀_lat : x₀ ∈ latitudeCircle n α := hpre x₀ hx₀B hy₀S
  have hy₀_lat : y₀ ∈ latitudeCircle n β := hlat x₀ hx₀_lat
  let eLast : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)
  have he_norm : ‖eLast‖ = 1 := by simp [eLast]
  have hcoord : ∀ z : EuclideanSpace ℝ (Fin n), ⟪eLast, z⟫_ℝ = z ⟨n - 1, by omega⟩ := fun z ↦ by
    simp [eLast, EuclideanSpace.inner_single_left]
  have hlat_inner : ∀ {θ : ℝ} {z : EuclideanSpace ℝ (Fin n)},
      z ∈ latitudeCircle n θ → ⟪eLast, z⟫_ℝ = Real.sin θ := fun hz ↦ by
    rw [hcoord]
    have hz' := (mem_latitudeCircle_iff.mp hz).2
    rwa [dite_eq_left (by omega : 0 < n)] at hz'
  have hRsymm_inner : ∀ i : Fin n, ⟪eLast, R.symm (x i)⟫_ℝ = Real.sin β := fun i ↦ by
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      have hsymm : R.symm (x i) = y₀ := by
        apply R.injective
        rw [R.apply_symm_apply, hi0, hx₀]
      rw [hsymm]
      exact hlat_inner hy₀_lat
    · have hik : (⟨i.val - 1, by omega⟩ : Fin (n - 1)).val + 1 = i.val := by
        change (i.val - 1) + 1 = i.val; omega
      have hxi : x i = x ⟨(⟨i.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ := by
        congr 1; exact Fin.ext hik.symm
      have hsymm : R.symm (x i) =
          parallelsMap n α β (x ⟨(⟨i.val - 1, by omega⟩ : Fin (n - 1)).val, by omega⟩) := by
        apply R.injective
        rw [R.apply_symm_apply, hxi, hR ⟨i.val - 1, by omega⟩]
      rw [hsymm]
      exact hlat_inner (hlat _ (hx_lat _))
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    basisOfLinearIndependentOfCardEqFinrank hx_li (by simp)
  set q : EuclideanSpace ℝ (Fin n) := Real.sin α • eLast
  set c : Fin n → ℝ := b.equivFun q
  have hq_sum : ∑ i : Fin n, c i • x i = q := by
    simpa [c, b] using b.sum_equivFun q
  have hsinα_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin α < Real.sin β :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hβ.le hαβ
  have hsum_c : ∑ i : Fin n, c i = 1 := by
    have hinner_q : ⟪eLast, q⟫_ℝ = Real.sin α := by
      rw [inner_smul_right, show ⟪eLast, eLast⟫_ℝ = 1 by
        rw [real_inner_self_eq_norm_sq, he_norm, one_pow], mul_one]
    have hinner_sum : ⟪eLast, ∑ i : Fin n, c i • x i⟫_ℝ = (∑ i : Fin n, c i) * Real.sin α := by
      rw [inner_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, hlat_inner (hx_lat i)]
    rw [hq_sum, hinner_q] at hinner_sum
    exact mul_right_cancel₀ hsinα_pos.ne' (by linarith)
  set z : EuclideanSpace ℝ (Fin n) := R.symm q
  have hz_sum : z = ∑ i : Fin n, c i • R.symm (x i) := by
    dsimp only [z]
    rw [← hq_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  have hz_inner : ⟪eLast, z⟫_ℝ = Real.sin β := by
    rw [hz_sum, inner_sum]
    calc ∑ i : Fin n, ⟪eLast, c i • R.symm (x i)⟫_ℝ
        = ∑ i : Fin n, c i * Real.sin β := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_smul_right, hRsymm_inner i]
      _ = (∑ i : Fin n, c i) * Real.sin β := (Finset.sum_mul _ _ _).symm
      _ = Real.sin β := by rw [hsum_c, one_mul]
  have hz_norm : ‖z‖ = Real.sin α := by
    rw [R.symm.norm_map, norm_smul, Real.norm_of_nonneg hsinα_pos.le, he_norm, mul_one]
  have hcs := real_inner_le_norm eLast z
  rw [hz_inner, he_norm, one_mul, hz_norm] at hcs
  linarith

/-! ### Affine maximal exponent of the unit ball and Lorentz cone maximal exponent -/

private lemma isAffinePositive_affineIterate {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hpos : IsAffinePositive (unitBall n) Φ) (k : ℕ) :
    IsAffinePositive (unitBall n) (affineIterate Φ k) := by
  rw [isAffinePositive_iff] at hpos ⊢
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    rw [affineIterate_succ, AffineMap.comp_apply]
    exact hpos _ (ih x hx)

private lemma affineIterate_injective {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Φ : V →ᵃ[ℝ] V} (hΦ : Function.Injective Φ) (k : ℕ) :
    Function.Injective (affineIterate Φ k) := by
  induction k with
  | zero => intro u v huv; simpa using huv
  | succ k ih =>
    intro u v huv
    rw [affineIterate_succ, AffineMap.comp_apply, AffineMap.comp_apply] at huv
    exact ih (hΦ huv)

private lemma exists_unitBall_primitive_index_eq_one :
    ∃ Φ : EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1),
      IsAffinePrimitive (unitBall 1) Φ ∧ affinePrimitivityIndex (unitBall 1) Φ = 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let Φ : EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun x ↦ (-(1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • e₀
      linear := (-(1 / 2 : ℝ)) • LinearMap.id
      map_vadd' := fun x v ↦ by
        simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_add]
        abel }
  have hΦ_coord : ∀ x : EuclideanSpace ℝ (Fin 1), (Φ x) 0 = (1 - x 0) / 2 := fun x ↦ by
    change (-(1 / 2 : ℝ)) * x 0 + (1 / 2 : ℝ) * e₀ 0 = (1 - x 0) / 2
    have he : e₀ 0 = 1 := by simp [e₀]
    rw [he]; ring
  have hnorm_one : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u‖ = |u 0| := fun u ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hpos : IsAffinePositive (unitBall 1) Φ := by
    rw [isAffinePositive_iff]
    intro x hx
    rw [mem_unitBall_iff, hnorm_one] at hx ⊢
    rw [hΦ_coord]
    have hbd := abs_le.mp hx
    rw [abs_le]
    constructor <;> linarith
  have hnot1 : ¬ IsStrictlyAffinePositive (unitBall 1) (affineIterate Φ 1) := by
    intro hsp
    rw [affineIterate_one, isStrictlyAffinePositive_iff] at hsp
    have hm : (-e₀) ∈ unitBall 1 := by
      rw [mem_unitBall_iff, norm_neg]; simp [e₀]
    have hint := hsp (-e₀) hm
    rw [mem_interior_unitBall_iff, hnorm_one, hΦ_coord] at hint
    have he : (-e₀) 0 = -1 := by simp [e₀]
    rw [he] at hint
    norm_num at hint
  have hsp2 : IsStrictlyAffinePositive (unitBall 1) (affineIterate Φ 2) := by
    rw [isStrictlyAffinePositive_iff]
    intro x hx
    rw [mem_unitBall_iff, hnorm_one] at hx
    rw [mem_interior_unitBall_iff, hnorm_one, affineIterate_succ, affineIterate_one,
      AffineMap.comp_apply, hΦ_coord, hΦ_coord]
    have hbd := abs_le.mp hx
    rw [abs_lt]
    constructor <;> linarith
  have hprim : IsAffinePrimitive (unitBall 1) Φ :=
    isAffinePrimitive_iff.mpr ⟨hpos, 2, by norm_num, hsp2⟩
  refine ⟨Φ, hprim, ?_⟩
  rw [affinePrimitivityIndex_eq_iff hprim (by norm_num)]
  refine ⟨hsp2, fun j hj hlt ↦ ?_⟩
  have hj1 : j = 1 := by omega
  subst hj1
  exact hnot1

private lemma exists_unitBall_primitive_index_eq_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      IsAffinePrimitive (unitBall n) Φ ∧ affinePrimitivityIndex (unitBall n) Φ = n + 1 := by
  obtain ⟨hc0, hc1, hA⟩ := gramMatrix_posDef hn
  set c : ℝ := 1 - 1 / (2 * (n : ℝ) ^ 2)
  have hdiag : ∀ i : Fin n, gramMatrix n c i i = 1 := fun i ↦ by
    rw [gramMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  obtain ⟨α, hα0, hαpi, x, hx_lat, hx_gram⟩ := lemma_gram_matrix1 hn hA hdiag
  have hx_S : ∀ i : Fin n, x i ∈ unitSphere n := fun i ↦
    (mem_latitudeCircle_iff.mp (hx_lat i)).1
  have hx_dist : ∀ i j : Fin n, i ≠ j →
      ‖x i - x j‖ ^ 2 = 2 * c ^ (min i.val j.val + 1) := fun i j hij ↦ by
    have hxi : ‖x i‖ = 1 := mem_unitSphere_iff.mp (hx_S i)
    have hxj : ‖x j‖ = 1 := mem_unitSphere_iff.mp (hx_S j)
    rw [norm_sub_sq_real, hxi, hxj, ← hx_gram i j, gramMatrix_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    ring
  have hcosα_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcosα_le : Real.cos α ≤ 1 := Real.cos_le_one α
  have hsqrtc_pos : 0 < √c := Real.sqrt_pos.mpr hc0
  have hsqrtc_lt : √c < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]; exact hc1
  set t : ℝ := √c * Real.cos α
  have ht_pos : 0 < t := mul_pos hsqrtc_pos hcosα_pos
  have ht_lt_cos : t < Real.cos α := by nlinarith
  have ht_lt_one : t < 1 := lt_of_lt_of_le ht_lt_cos hcosα_le
  set β : ℝ := Real.arccos t
  have hαβ : α < β := by
    have hcos_eq : Real.arccos (Real.cos α) = α :=
      Real.arccos_cos hα0.le (by linarith [Real.pi_pos])
    rw [← hcos_eq]
    exact Real.arccos_lt_arccos (by linarith) ht_lt_cos hcosα_le
  have hβpi : β < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr ht_pos
  have hcosβ_eq : Real.cos β = t := Real.cos_arccos (by linarith) ht_lt_one.le
  have hratio_sq : (Real.cos β / Real.cos α) ^ 2 = c := by
    rw [hcosβ_eq]
    dsimp [t]
    rw [mul_div_cancel_right₀ _ hcosα_pos.ne', Real.sq_sqrt hc0.le]
  set Ψ := parallelsMap n α β
  obtain ⟨⟨hΨpos, hΨbij⟩, hΨlat, hΨdist, _⟩ :=
    lemma_parallels (by omega : 1 ≤ n) hα0 hαβ hβpi
  let y : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ Ψ (x i)
  have hy_S : ∀ i : Fin n, y i ∈ unitSphere n := fun i ↦
    (mem_latitudeCircle_iff.mp (hΨlat (x i) (hx_lat i))).1
  let ySub : Fin (n - 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ y ⟨i.val, by omega⟩
  let xShift : Fin (n - 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ x ⟨i.val + 1, by omega⟩
  have hySub_S : ∀ i : Fin (n - 1), ySub i ∈ unitSphere n := fun i ↦ hy_S ⟨i.val, by omega⟩
  have hxShift_S : ∀ i : Fin (n - 1), xShift i ∈ unitSphere n := fun i ↦ hx_S ⟨i.val + 1, by omega⟩
  have hdist_match : ∀ i j : Fin (n - 1), ‖ySub i - ySub j‖ = ‖xShift i - xShift j‖ := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have hij0 : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨j.val, by omega⟩ := fun h ↦
        hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))
      have hij1 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := fun h ↦
        hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      have hsq : ‖ySub i - ySub j‖ ^ 2 = ‖xShift i - xShift j‖ ^ 2 := by
        change ‖Ψ (x ⟨i.val, by omega⟩) - Ψ (x ⟨j.val, by omega⟩)‖ ^ 2 =
          ‖x ⟨i.val + 1, by omega⟩ - x ⟨j.val + 1, by omega⟩‖ ^ 2
        rw [hΨdist _ (hx_lat _) _ (hx_lat _), mul_pow, hratio_sq,
          hx_dist _ _ hij0, hx_dist _ _ hij1]
        have hmin : min (i.val + 1) (j.val + 1) + 1 = (min i.val j.val + 1) + 1 := by omega
        rw [hmin, pow_succ]
        ring
      nlinarith [norm_nonneg (ySub i - ySub j), norm_nonneg (xShift i - xShift j)]
  obtain ⟨R, hR⟩ := (lemma_gram_matrix2 hySub_S hxShift_S).mpr hdist_match
  let Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    R.toAffineIsometryEquiv.toAffineMap.comp Ψ
  have hΦ_pos : IsAffinePositive (unitBall n) Φ := by
    rw [isAffinePositive_iff]
    intro z hz
    rw [mem_unitBall_iff]
    change ‖R (Ψ z)‖ ≤ 1
    rw [R.norm_map]
    exact mem_unitBall_iff.mp (isAffinePositive_iff.mp hΨpos z hz)
  have hΦ_inj : Function.Injective Φ := R.injective.comp hΨbij.injective
  have hΦ_step : ∀ i : Fin (n - 1),
      Φ (x ⟨i.val, by omega⟩) = x ⟨i.val + 1, by omega⟩ := fun i ↦ hR i
  have hx_li : LinearIndependent ℝ x := by
    have hgram : Matrix.gram ℝ x = gramMatrix n c := by
      ext i j; rw [Matrix.gram_apply, hx_gram i j]
    exact Matrix.linearIndependent_of_posDef_gram (hgram ▸ hA)
  let p : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ affineIterate Φ k (x ⟨0, by omega⟩)
  have hp_lt : ∀ k : ℕ, (hk : k < n) → p k = x ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; simp [p]
    | succ k ih =>
      intro hk
      dsimp [p]
      rw [affineIterate_succ, AffineMap.comp_apply, show affineIterate Φ k (x ⟨0, by omega⟩) =
        p k from rfl, ih (by omega)]
      exact hΦ_step ⟨k, by omega⟩
  have hp_sphere : ∀ k ≤ n, p k ∈ unitSphere n := fun k hk ↦ by
    by_cases hkn : k < n
    · rw [hp_lt k hkn]; exact hx_S ⟨k, hkn⟩
    · have hkeq : k = n := by omega
      rw [hkeq]
      dsimp [p]
      have hpow : affineIterate Φ n (x ⟨0, by omega⟩) =
          Φ (affineIterate Φ (n - 1) (x ⟨0, by omega⟩)) := by
        have hm : (n - 1) + 1 = n := by omega
        calc affineIterate Φ n (x ⟨0, by omega⟩)
            = affineIterate Φ ((n - 1) + 1) (x ⟨0, by omega⟩) := by rw [hm]
          _ = Φ (affineIterate Φ (n - 1) (x ⟨0, by omega⟩)) := by
              rw [affineIterate_succ, AffineMap.comp_apply]
      rw [hpow, show affineIterate Φ (n - 1) (x ⟨0, by omega⟩) = p (n - 1) from rfl,
        hp_lt (n - 1) (by omega)]
      change R (Ψ (x ⟨n - 1, by omega⟩)) ∈ unitSphere n
      rw [mem_unitSphere_iff, R.norm_map]
      exact mem_unitSphere_iff.mp (hy_S ⟨n - 1, by omega⟩)
  let Aset : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ contactSet n (affineIterate Φ k)
  have hstrict : ∀ k ≤ n, Aset (k + 1) ⊂ Aset k := fun k hk ↦ by
    refine lt_of_le_of_ne (contactSet_iterate_antitone hΦ_pos k) fun heq ↦ ?_
    have hmem_k : p k ∈ Aset k := by
      refine mem_contactSet_iff.mpr ⟨hp_sphere k hk, x ⟨0, by omega⟩, hx_S _, rfl⟩
    rw [← heq] at hmem_k
    obtain ⟨_, z, hzS, hz_eq⟩ := mem_contactSet_iff.mp hmem_k
    rw [affineIterate_succ', AffineMap.comp_apply] at hz_eq
    have hΦz : R (Ψ z) = x ⟨0, by omega⟩ := affineIterate_injective hΦ_inj k hz_eq
    have hz_notB : z ∉ unitBall n :=
      lemma_yn_add_one hn hα0 hαβ hβpi hx_li hx_lat hR hΦz
    exact hz_notB (mem_unitBall_iff.mpr (mem_unitSphere_iff.mp hzS).le)
  have hA_empty : Aset (n + 1) = ∅ :=
    subsphere_strict_chain_empty
      (fun k _ ↦ isSubsphere_contactSet (isAffinePositive_affineIterate hΦ_pos k)) hstrict
  have hsp_succ : IsStrictlyAffinePositive (unitBall n) (affineIterate Φ (n + 1)) :=
    isStrictlyAffinePositive_of_contactSet_empty (by omega)
      (isAffinePositive_affineIterate hΦ_pos (n + 1)) hA_empty
  have hprim : IsAffinePrimitive (unitBall n) Φ :=
    isAffinePrimitive_iff.mpr ⟨hΦ_pos, n + 1, Nat.succ_pos n, hsp_succ⟩
  refine ⟨Φ, hprim, ?_⟩
  rw [affinePrimitivityIndex_eq_iff hprim (Nat.succ_pos n)]
  refine ⟨hsp_succ, fun j hj hlt hsp_j ↦ ?_⟩
  rw [isStrictlyAffinePositive_iff] at hsp_j
  have hx0B : x ⟨0, by omega⟩ ∈ unitBall n :=
    mem_unitBall_iff.mpr (mem_unitSphere_iff.mp (hx_S ⟨0, by omega⟩)).le
  have hint := hsp_j (x ⟨0, by omega⟩) hx0B
  rw [mem_interior_unitBall_iff] at hint
  have hpj : ‖p j‖ = 1 := mem_unitSphere_iff.mp (hp_sphere j (by omega))
  change ‖p j‖ < 1 at hint
  linarith

/-- Existence of a `B_n`-primitive affine map attaining the affine primitivity index `n + 1`. -/
theorem exists_unitBall_primitive_index_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      IsAffinePrimitive (unitBall n) Φ ∧ affinePrimitivityIndex (unitBall n) Φ = n + 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact exists_unitBall_primitive_index_eq_one
  · exact exists_unitBall_primitive_index_eq_two_le hn2

/-- For every integer `n ≥ 1`, the affine maximal exponent of `unitBall n` is
`γ_aff(B_n) = n + 1`. -/
theorem theorem_affine {n : ℕ} (hn : 1 ≤ n) :
    affineMaximalExponent (unitBall n) = (n + 1 : ℕ) := by
  apply le_antisymm
  · exact affineMaximalExponent_unitBall_le hn
  · obtain ⟨Φ, hΦ, hidx⟩ := exists_unitBall_primitive_index_eq hn
    have hle := le_affineMaximalExponent hΦ
    rwa [hidx] at hle

/-- The maximal exponent of the `n`-dimensional Lorentz cone equals `n` for every `n ≥ 1`. -/
theorem maximalExponent_lorentzCone {n : ℕ} (hn : 1 ≤ n) :
    maximalExponent (lorentzCone n) = (n : ℕ) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => exact maximalExponent_lorentzCone_one
    | succ k =>
      rw [maximalExponent_lorentzCone_succ_eq_affine (k + 1), theorem_affine (by omega)]

/-- For every `n ≥ 1`, every `L_n`-primitive linear map `Ψ : ℝ^n → ℝ^n` satisfies
`γ(L_n, Ψ) ≤ n`, and there exists an `L_n`-primitive map with `γ(L_n, Ψ) = n`. -/
theorem theorem_main {n : ℕ} (hn : 1 ≤ n) :
    (∀ Ψ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      IsConePrimitive (lorentzCone n) Ψ → primitivityIndex (lorentzCone n) Ψ ≤ n) ∧
    (∃ Ψ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      IsConePrimitive (lorentzCone n) Ψ ∧ primitivityIndex (lorentzCone n) Ψ = n) := by
  refine ⟨fun Ψ hΨ ↦ ?_, ?_⟩
  · have hle := le_maximalExponent hΨ
    rw [maximalExponent_lorentzCone hn] at hle
    exact Nat.cast_le.mp hle
  · cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        exact ⟨LinearMap.id, isConePrimitive_id_lorentzCone_one,
          primitivityIndex_lorentzCone_one_eq_one isConePrimitive_id_lorentzCone_one⟩
      | succ k =>
        obtain ⟨Φ, hΦ, hidx⟩ := exists_unitBall_primitive_index_eq (n := k + 1) (by omega)
        obtain ⟨Ψ, hΨ, hidxΨ⟩ := exists_lorentzCone_primitive_of_unitBall hΦ
        exact ⟨Ψ, hΨ, hidxΨ.trans hidx⟩

end

end

end Papers.arxiv_2311_18634
