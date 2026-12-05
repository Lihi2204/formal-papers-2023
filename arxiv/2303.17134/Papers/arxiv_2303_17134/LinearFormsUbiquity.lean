module

public import Papers.arxiv_2303_17134.LinearFormsModification

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Rectangular Ubiquity for Systems of Linear Forms

This module formalizes the resonant hyperplane family on the unit cube, the water-filled ubiquity
and approximating radius functions, their tuple `λ`-regularity and limsup inclusion properties, and
the rectangular ubiquity lemma for systems of linear forms from Dmitry Kleinbock
and Baowei Wang, *Measure theoretic laws for limsup sets defined by rectangles*
(`arXiv:2303.17134`).

## Main declarations

- Resonant hyperplanes, weights, and water-filled ubiquity radii:
  `Papers.arxiv_2303_17134.LinearFormsResonantIdx`,
  `Papers.arxiv_2303_17134.linearFormsResonantSet`,
  `Papers.arxiv_2303_17134.linearFormsWeight`,
  `Papers.arxiv_2303_17134.finite_linearFormsWeight_lt`,
  `Papers.arxiv_2303_17134.linearFormsRhoTilde`,
  `Papers.arxiv_2303_17134.linearFormsCutoff`,
  `Papers.arxiv_2303_17134.linearFormsRho`,
  `Papers.arxiv_2303_17134.linearFormsPsi`.
- Regularity, limsup comparison, and rectangular ubiquity:
  `Papers.arxiv_2303_17134.linearFormsPsi_and_rho_properties`,
  `Papers.arxiv_2303_17134.isTupleLambdaRegular_linearFormsPsi`,
  `Papers.arxiv_2303_17134.isRectUbiquitous_linearForms`.

## Source correspondence

- `main.tex` (`arXiv:2303.17134`):
  - Section 6, lines 1175–1231: `LinearFormsResonantIdx`, `linearFormsResonantSet`,
    `linearFormsWeight`, `linearFormsRhoTilde`, `linearFormsRho`, `linearFormsPsi`.
  - Section 6, Lemma  (lines 1232–1285): `linearFormsPsi_and_rho_properties`,
    `isTupleLambdaRegular_linearFormsPsi`, `isRectUbiquitous_linearForms`.

## Formalization Notes

- In Section 6 (`\eqref{f10}` and line 1227), `linearFormsRhoTilde` uses the capped water-filling
  vector `waterFillVec` rather than the uncapped formula
  $\varphi_i(u) (\prod_j \varphi_j(u) \prod_k \Phi_k(u))^{-1/d}$, ensuring
  $\widetilde{\rho}_i(u) \le 1$ when $d \ge 2$ so Minkowski's theorem yields a nonzero integer
  vector $\mathbf{q} \ne 0$ and rectangular ubiquity holds in `isRectUbiquitous_linearForms`.
-/

@[expose] public section

namespace Papers.arxiv_2303_17134

open Filter MeasureTheory Metric Real Set TopologicalSpace
open scoped ENNReal NNReal Topology

section LinearFormsUbiquity

/-- Resonant index type `J` for systems of linear forms: pairs `(q, p) ∈ (ℤ^h \ {0}) × ℤ^d`
satisfying `|p_i| ≤ h · max_k |q_k|`. -/
abbrev LinearFormsResonantIdx (d h : ℕ) : Type :=
  {qp : (Fin h → ℤ) × (Fin d → ℤ) //
    qp.1 ≠ 0 ∧ ∀ i, (qp.2 i).natAbs ≤ h * (Finset.univ.sup fun k ↦ (qp.1 k).natAbs)}

/-- Coordinatewise resonant hyperplane `{a ∈ [0, 1]^h | ∑_k a_k q_k = p_i}` in `UnitCube h`. -/
def linearFormsResonantSet (d h : ℕ) (α : LinearFormsResonantIdx d h) :
    Fin d → Set (UnitCube h) :=
  fun i ↦ {a : UnitCube h | a.1 ∈ affineHyperplane α.1.1 (α.1.2 i)}

/-- Definitional unfolding of `linearFormsResonantSet`. -/
theorem linearFormsResonantSet_def (d h : ℕ) (α : LinearFormsResonantIdx d h) :
    linearFormsResonantSet d h α =
      fun i ↦ {a : UnitCube h | a.1 ∈ affineHyperplane α.1.1 (α.1.2 i)} := rfl

@[simp, grind =] theorem mem_linearFormsResonantSet_iff {d h : ℕ}
    {α : LinearFormsResonantIdx d h} {i : Fin d} {a : UnitCube h} :
    a ∈ linearFormsResonantSet d h α i ↔ a.1 ∈ affineHyperplane α.1.1 (α.1.2 i) := Iff.rfl

/-- Weight `β(α) = max_k Φ_k⁻¹(|q_k|⁺)` of a linear-forms resonant index `α = (q, p)`. -/
noncomputable def linearFormsWeight {d h : ℕ} (Φ : Fin h → ℕ → ℕ)
    (α : LinearFormsResonantIdx d h) : ℝ :=
  ((Finset.univ.sup fun k ↦ phiGenInv (Φ k) (posIntAbs (α.1.1 k)) : ℕ) : ℝ)

/-- Definitional unfolding of `linearFormsWeight`. -/
theorem linearFormsWeight_def {d h : ℕ} (Φ : Fin h → ℕ → ℕ) (α : LinearFormsResonantIdx d h) :
    linearFormsWeight Φ α =
      ((Finset.univ.sup fun k ↦ phiGenInv (Φ k) (posIntAbs (α.1.1 k)) : ℕ) : ℝ) := rfl

/-- Finiteness of sublevel sets `{α | linearFormsWeight Φ α < B}` when `Φ` is monotone and tends
to `∞`. -/
theorem finite_linearFormsWeight_lt {d h : ℕ} {Φ : Fin h → ℕ → ℕ}
    (hΦ_mono : ∀ k, MonotoneOn (Φ k) (Set.Ici 1)) (hΦ_top : ∀ k, Tendsto (Φ k) atTop atTop)
    (B : ℝ) : {α : LinearFormsResonantIdx d h | linearFormsWeight Φ α < B}.Finite := by
  let U : ℕ := Nat.ceil (max 0 B)
  have hQ_fin := finite_uq_le hΦ_mono hΦ_top U
  let K_p : ℕ := h * (Finset.univ.sup fun k ↦ Φ k (max 1 U))
  let P_fin : Set (Fin d → ℤ) := {p | ∀ i, p i ∈ Set.Icc (-(K_p : ℤ)) K_p}
  have hP_fin : P_fin.Finite := Set.Finite.pi' fun _ ↦ Set.finite_Icc _ _
  refine ((hQ_fin.prod hP_fin).preimage Subtype.coe_injective.injOn).subset fun α hα ↦ ?_
  have hle_U : (Finset.univ.sup fun k ↦ phiGenInv (Φ k) (posIntAbs (α.1.1 k))) ≤ U := by
    have hlt : ((Finset.univ.sup fun k ↦ phiGenInv (Φ k) (posIntAbs (α.1.1 k)) : ℕ) : ℝ) ≤
        (U : ℝ) := (hα.le.trans (le_max_right 0 B)).trans (Nat.le_ceil _)
    exact Nat.cast_le.mp hlt
  refine ⟨hle_U, fun i ↦ abs_le.mp ?_⟩
  have hsup_le : (Finset.univ.sup fun k ↦ (α.1.1 k).natAbs) ≤
      Finset.univ.sup fun k ↦ Φ k (max 1 U) := Finset.sup_mono_fun fun k _ ↦ by
    have hk := (phiGenInv_le_iff (hΦ_mono k) (hΦ_top k) (le_max_left 1 U)).mp
      ((Finset.le_sup (f := fun j ↦ phiGenInv (Φ j) (posIntAbs (α.1.1 j)))
        (Finset.mem_univ k)).trans (hle_U.trans (le_max_right 1 U)))
    exact (natAbs_le_posIntAbs _).trans hk
  have hp_le : (α.1.2 i).natAbs ≤ K_p := (α.2.2 i).trans (Nat.mul_le_mul_left h hsup_le)
  simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hp_le

/-- Capped auxiliary Minkowski radius `ρ̃_i(u)` obtained by water-filling `φ · u` up to product
`(∏_k Φ_k(u))⁻¹`. -/
noncomputable def linearFormsRhoTilde {d h : ℕ} (φ : Fin d → ℕ → ℝ) (Φ : Fin h → ℕ → ℕ)
    (i : Fin d) (u : ℕ) : ℝ :=
  waterFillVec (fun j ↦ φ j u) (∏ k : Fin h, (Φ k u : ℝ))⁻¹ i

/-- Definitional unfolding of `linearFormsRhoTilde`. -/
theorem linearFormsRhoTilde_def {d h : ℕ} (φ : Fin d → ℕ → ℝ) (Φ : Fin h → ℕ → ℕ)
    (i : Fin d) (u : ℕ) :
    linearFormsRhoTilde φ Φ i u =
      waterFillVec (fun j ↦ φ j u) (∏ k : Fin h, (Φ k u : ℝ))⁻¹ i := rfl

/-- Geometric cutoff factor `K(d, h)` separating main and small-norm resonant vectors. -/
def linearFormsCutoff (d h : ℕ) : ℕ := 4 * h * 3 ^ h * (4 * max 1 h) ^ d + 2

/-- Definitional unfolding of `linearFormsCutoff`. -/
theorem linearFormsCutoff_def (d h : ℕ) :
    linearFormsCutoff d h = 4 * h * 3 ^ h * (4 * max 1 h) ^ d + 2 := rfl

/-- Water-filled rectangular ubiquity function `ρ_i(t) = K · ρ̃_i(max 1 ⌊t⌋₊) / max_k Φ_k(...)`. -/
noncomputable def linearFormsRho {d h : ℕ} (φ : Fin d → ℕ → ℝ) (Φ : Fin h → ℕ → ℕ)
    (i : Fin d) (t : ℝ) : ℝ :=
  (linearFormsCutoff d h : ℝ) * linearFormsRhoTilde φ Φ i (max 1 ⌊t⌋₊) /
    ((Finset.univ.sup fun k ↦ Φ k (max 1 ⌊t⌋₊) : ℕ) : ℝ)

/-- Definitional unfolding of `linearFormsRho`. -/
theorem linearFormsRho_def {d h : ℕ} (φ : Fin d → ℕ → ℝ) (Φ : Fin h → ℕ → ℕ)
    (i : Fin d) (t : ℝ) :
    linearFormsRho φ Φ i t =
      (linearFormsCutoff d h : ℝ) * linearFormsRhoTilde φ Φ i (max 1 ⌊t⌋₊) /
        ((Finset.univ.sup fun k ↦ Φ k (max 1 ⌊t⌋₊) : ℕ) : ℝ) := rfl

/-- Approximating radius `ψ_i(t) = h⁻¹ · φ_i(max 1 ⌊t⌋₊) / max_k Φ_k(max 1 ⌊t⌋₊)`. -/
noncomputable def linearFormsPsi {d h : ℕ} (φ : Fin d → ℕ → ℝ) (Φ : Fin h → ℕ → ℕ)
    (i : Fin d) (t : ℝ) : ℝ :=
  (1 / (h : ℝ)) * (φ i (max 1 ⌊t⌋₊) / ((Finset.univ.sup fun k ↦ Φ k (max 1 ⌊t⌋₊) : ℕ) : ℝ))

/-- Definitional unfolding of `linearFormsPsi`. -/
theorem linearFormsPsi_def {d h : ℕ} (φ : Fin d → ℕ → ℝ) (Φ : Fin h → ℕ → ℕ)
    (i : Fin d) (t : ℝ) :
    linearFormsPsi φ Φ i t =
      (1 / (h : ℝ)) *
        (φ i (max 1 ⌊t⌋₊) / ((Finset.univ.sup fun k ↦ Φ k (max 1 ⌊t⌋₊) : ℕ) : ℝ)) := rfl

@[simp, grind =] theorem linearFormsRho_natCast {d h : ℕ} (φ : Fin d → ℕ → ℝ)
    (Φ : Fin h → ℕ → ℕ) (i : Fin d) {u : ℕ} (hu : 1 ≤ u) :
    linearFormsRho φ Φ i (u : ℝ) =
      (linearFormsCutoff d h : ℝ) * linearFormsRhoTilde φ Φ i u /
        ((Finset.univ.sup fun k ↦ Φ k u : ℕ) : ℝ) := by
  rw [linearFormsRho_def, Nat.floor_natCast, max_eq_right hu]

@[simp, grind =] theorem linearFormsPsi_natCast {d h : ℕ} (φ : Fin d → ℕ → ℝ)
    (Φ : Fin h → ℕ → ℕ) (i : Fin d) {u : ℕ} (hu : 1 ≤ u) :
    linearFormsPsi φ Φ i (u : ℝ) =
      (1 / (h : ℝ)) * (φ i u / ((Finset.univ.sup fun k ↦ Φ k u : ℕ) : ℝ)) := by
  rw [linearFormsPsi_def, Nat.floor_natCast, max_eq_right hu]

/-- Key analytical properties of `linearFormsRho` and `linearFormsPsi` for applying the general
rectangular full-measure theorem in downstream applications. -/
theorem linearFormsPsi_and_rho_properties {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    {φ : Fin d → ℕ → ℝ} {Φ : Fin h → ℕ → ℕ}
    (hφ_pos : ∀ i u, 0 < φ i u) (hφ_anti : ∀ i, Antitone (φ i))
    (hΦ_pos : ∀ k, ∀ u ≥ 1, 1 ≤ Φ k u) (hΦ_mono : ∀ k, MonotoneOn (Φ k) (Set.Ici 1))
    (hΦ_top : ∀ k, Tendsto (Φ k) atTop atTop) :
    (∀ i, Antitone (linearFormsPsi φ Φ i)) ∧
    (∀ i t, 0 < linearFormsPsi φ Φ i t) ∧
    (∀ i, Tendsto (linearFormsRho φ Φ i) atTop (𝓝 0)) ∧
    (∀ {u : ℕ}, 1 ≤ u → (∀ i, φ i u ≤ 1) → (∏ i, φ i u) * (∏ k, (Φ k u : ℝ)) ≤ 1 →
      (∀ i, linearFormsPsi φ Φ i (u : ℝ) ≤ linearFormsRho φ Φ i (u : ℝ)) ∧
      (∏ i, (linearFormsPsi φ Φ i (u : ℝ) / linearFormsRho φ Φ i (u : ℝ))) =
        ((h : ℝ) * (linearFormsCutoff d h : ℝ)) ^ (- (d : ℤ)) *
          (∏ i, φ i u) * (∏ k, (Φ k u : ℝ))) ∧
    ∀ A ∈ rectLimsupSet (linearFormsResonantSet d h) (linearFormsWeight Φ) (linearFormsPsi φ Φ),
      (fun i ↦ (A i).1) ∈ linearFormsLimsupSet φ Φ := by
  let k₀ : Fin h := ⟨0, hh⟩
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hS_pos : ∀ u ≥ 1, 0 < ((Finset.univ.sup fun k ↦ Φ k u : ℕ) : ℝ) := fun u hu ↦ by
    have : 1 ≤ Finset.univ.sup fun k ↦ Φ k u :=
      (hΦ_pos k₀ u hu).trans (Finset.le_sup (f := fun k ↦ Φ k u) (Finset.mem_univ k₀))
    exact_mod_cast (Nat.succ_le_iff.mp this)
  refine ⟨fun i t₁ t₂ hle ↦ ?_, fun i t ↦ ?_, fun i ↦ ?_, fun {u} hu hφ1 hg2 ↦ ?_, fun A hA ↦ ?_⟩
  · have hm : max 1 ⌊t₁⌋₊ ≤ max 1 ⌊t₂⌋₊ := max_le_max_left 1 (Nat.floor_mono hle)
    have hS_le : ((Finset.univ.sup fun k ↦ Φ k (max 1 ⌊t₁⌋₊) : ℕ) : ℝ) ≤
        ((Finset.univ.sup fun k ↦ Φ k (max 1 ⌊t₂⌋₊) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Finset.sup_mono_fun fun k _ ↦
        hΦ_mono k (le_max_left 1 _) (le_max_left 1 _) hm)
    rw [linearFormsPsi_def, linearFormsPsi_def]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (hφ_pos i _).le (hφ_anti i hm)
      (hS_pos _ (le_max_left 1 _)) hS_le) (by positivity)
  · rw [linearFormsPsi_def]
    exact mul_pos (by positivity) (div_pos (hφ_pos i _) (hS_pos _ (le_max_left 1 _)))
  · have hρ_tilde_le1 : ∀ u, linearFormsRhoTilde φ Φ i u ≤ 1 := fun u ↦ by
      rw [linearFormsRhoTilde_def]
      by_cases h1 : 1 ≤ d ∧ (∀ j, 0 < φ j u ∧ φ j u ≤ 1) ∧
          (∏ j, φ j u ≤ (∏ k, (Φ k u : ℝ))⁻¹) ∧ (∏ k, (Φ k u : ℝ))⁻¹ ≤ 1
      · exact (waterFillVec_spec h1.1 (fun j ↦ (h1.2.1 j).1) (fun j ↦ (h1.2.1 j).2)
          h1.2.2.1 h1.2.2.2).2.2.1 i
      · rw [waterFillVec_def, dite_eq_right_of_eq_false (eq_false h1)]
    have hρ_nonneg : ∀ᶠ t : ℝ in atTop, 0 ≤ linearFormsRho φ Φ i t := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [linearFormsRho_def]
      have hrt_nn : 0 ≤ linearFormsRhoTilde φ Φ i (max 1 ⌊t⌋₊) := by
        rw [linearFormsRhoTilde_def, waterFillVec_def]
        by_cases h1 : 1 ≤ d ∧ (∀ j, 0 < φ j (max 1 ⌊t⌋₊) ∧ φ j (max 1 ⌊t⌋₊) ≤ 1) ∧
            (∏ j, φ j (max 1 ⌊t⌋₊) ≤ (∏ k, (Φ k (max 1 ⌊t⌋₊) : ℝ))⁻¹) ∧
            (∏ k, (Φ k (max 1 ⌊t⌋₊) : ℝ))⁻¹ ≤ 1
        · obtain ⟨h0, _, _, _⟩ :=
            waterFillVec_spec h1.1 (fun j ↦ (h1.2.1 j).1) (fun j ↦ (h1.2.1 j).2) h1.2.2.1 h1.2.2.2
          exact (h0 i).le
        · rw [dite_eq_right_of_eq_false (eq_false h1)]; exact zero_le_one
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hrt_nn) (Nat.cast_nonneg _)
    have hS_t_top : Tendsto (fun t : ℝ ↦ ((Finset.univ.sup fun k ↦ Φ k (max 1 ⌊t⌋₊) : ℕ) : ℝ))
        atTop atTop :=
      tendsto_atTop_mono (fun t ↦ Nat.cast_le.mpr
        (Finset.le_sup (f := fun k ↦ Φ k (max 1 ⌊t⌋₊)) (Finset.mem_univ k₀)))
        (tendsto_natCast_atTop_atTop.comp ((hΦ_top k₀).comp
          (tendsto_atTop_mono (fun _ ↦ le_max_right 1 _) tendsto_nat_floor_atTop)))
    have hK_inv_zero : Tendsto (fun t : ℝ ↦ (linearFormsCutoff d h : ℝ) *
        (((Finset.univ.sup fun k ↦ Φ k (max 1 ⌊t⌋₊) : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hS_t_top).const_mul (linearFormsCutoff d h : ℝ)
    refine squeeze_zero' hρ_nonneg (Filter.Eventually.of_forall fun t ↦ ?_) hK_inv_zero
    rw [linearFormsRho_def, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (hρ_tilde_le1 _)) (by positivity)
  · have hP_ge1 : 1 ≤ ∏ k : Fin h, (Φ k u : ℝ) :=
      Finset.one_le_prod₀ fun k _ ↦ by exact_mod_cast hΦ_pos k u hu
    have hP_pos : 0 < ∏ k : Fin h, (Φ k u : ℝ) := zero_lt_one.trans_le hP_ge1
    have hprod_le : (∏ i, φ i u) ≤ (∏ k, (Φ k u : ℝ))⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hP_pos]; exact hg2
    obtain ⟨hrt_pos, hrt_ge, _, hrt_prod⟩ :=
      waterFillVec_spec hd (fun i ↦ hφ_pos i u) hφ1 hprod_le (inv_le_one_of_one_le₀ hP_ge1)
    have hK_ge1 : (1 : ℝ) ≤ (linearFormsCutoff d h : ℝ) := by
      rw [linearFormsCutoff_def]
      exact_mod_cast (by omega : 1 ≤ 4 * h * 3 ^ h * (4 * max 1 h) ^ d + 2)
    have hK_pos : (0 : ℝ) < (linearFormsCutoff d h : ℝ) := zero_lt_one.trans_le hK_ge1
    have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hSu_pos : 0 < ((Finset.univ.sup fun k ↦ Φ k u : ℕ) : ℝ) := hS_pos u hu
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [linearFormsPsi_natCast φ Φ i hu, linearFormsRho_natCast φ Φ i hu, linearFormsRhoTilde_def]
      calc (1 / (h : ℝ)) * (φ i u / ((Finset.univ.sup fun k ↦ Φ k u : ℕ) : ℝ))
          ≤ 1 * (φ i u / ((Finset.univ.sup fun k ↦ Φ k u : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hh_ge1 hh_pos.le)
              (div_nonneg (hφ_pos i u).le hSu_pos.le)
        _ = φ i u / ((Finset.univ.sup fun k ↦ Φ k u : ℕ) : ℝ) := one_mul _
        _ ≤ (linearFormsCutoff d h : ℝ) *
              waterFillVec (fun j ↦ φ j u) (∏ k, (Φ k u : ℝ))⁻¹ i /
              ((Finset.univ.sup fun k ↦ Φ k u : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right
              ((hrt_ge i).trans (le_mul_of_one_le_left (hrt_pos i).le hK_ge1)) hSu_pos.le
    · have hdiv_i : ∀ i : Fin d,
          linearFormsPsi φ Φ i (u : ℝ) / linearFormsRho φ Φ i (u : ℝ) =
            ((h : ℝ) * (linearFormsCutoff d h : ℝ))⁻¹ *
              (φ i u / waterFillVec (fun j ↦ φ j u) (∏ k, (Φ k u : ℝ))⁻¹ i) := fun i ↦ by
        rw [linearFormsPsi_natCast φ Φ i hu, linearFormsRho_natCast φ Φ i hu,
          linearFormsRhoTilde_def]
        have h1 := hh_pos.ne'; have h2 := hK_pos.ne'
        have h3 := hSu_pos.ne'; have h4 := (hrt_pos i).ne'
        field_simp [h1, h2, h3, h4]
      simp_rw [hdiv_i]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_div_distrib, hrt_prod, div_inv_eq_mul, ← mul_assoc, zpow_neg, zpow_natCast,
        inv_pow]
  · refine ⟨⟨fun i k ↦ (A i).2.1 k, fun i k ↦ (A i).2.2 k⟩, ?_⟩
    rw [mem_rectLimsupSet_iff] at hA
    let u_of : LinearFormsResonantIdx d h → ℕ := fun α ↦
      Finset.univ.sup fun k ↦ phiGenInv (Φ k) (posIntAbs (α.1.1 k))
    have h_u_mem : ∀ α, A ∈ rectNeighborhood (linearFormsResonantSet d h α)
        (fun i ↦ linearFormsPsi φ Φ i (linearFormsWeight Φ α)) →
        1 ≤ u_of α ∧ ∃ q : Fin h → ℤ, q ≠ 0 ∧
          (∀ i, distToInt (∑ k, (A i).1 k * (q k : ℝ)) < φ i (u_of α)) ∧
          (∀ k, (q k).natAbs ≤ Φ k (u_of α)) := by
      intro α hα_mem
      have hu1 : 1 ≤ u_of α := (one_le_phiGenInv (hΦ_top k₀) _).trans
        (Finset.le_sup (f := fun k ↦ phiGenInv (Φ k) (posIntAbs (α.1.1 k))) (Finset.mem_univ k₀))
      have hq_bound : ∀ k, (α.1.1 k).natAbs ≤ Φ k (u_of α) := fun k ↦
        (natAbs_le_posIntAbs _).trans ((phiGenInv_le_iff (hΦ_mono k) (hΦ_top k) hu1).mp
          (Finset.le_sup (f := fun j ↦ phiGenInv (Φ j) (posIntAbs (α.1.1 j))) (Finset.mem_univ k)))
      have hnorm_le : intVecNorm α.1.1 ≤ ((Finset.univ.sup fun k ↦ Φ k (u_of α) : ℕ) : ℝ) := by
        obtain ⟨k_m, hk_m⟩ := exists_abs_eq_intVecNorm α.2.1
        rw [← hk_m, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact Nat.cast_le.mpr ((hq_bound k_m).trans
          (Finset.le_sup (f := fun k ↦ Φ k (u_of α)) (Finset.mem_univ k_m)))
      refine ⟨hu1, α.1.1, α.2.1, fun i ↦ ?_, hq_bound⟩
      have hi := mem_rectNeighborhood_iff.mp hα_mem i
      rw [linearFormsWeight_def, linearFormsPsi_natCast φ Φ i hu1] at hi
      obtain ⟨b, hb_hyp, hdist_b⟩ := Metric.mem_thickening_iff.mp hi
      have hth_real : (A i).1 ∈ Metric.thickening
          ((1 / (h : ℝ)) * (φ i (u_of α) / ((Finset.univ.sup fun k ↦ Φ k (u_of α) : ℕ) : ℝ)))
          (affineHyperplane α.1.1 (α.1.2 i)) :=
        Metric.mem_thickening_iff.mpr ⟨b.1, hb_hyp, hdist_b⟩
      have hpsi_pos : 0 < (1 / (h : ℝ)) *
          (φ i (u_of α) / ((Finset.univ.sup fun k ↦ Φ k (u_of α) : ℕ) : ℝ)) :=
        mul_pos (by positivity) (div_pos (hφ_pos i _) (hS_pos _ hu1))
      have hlt := abs_dot_sub_lt_of_mem_thickening_affineHyperplane hpsi_pos α.2.1 hth_real
      refine (distToInt_lt_iff.mpr ⟨α.1.2 i, hlt⟩).trans_le ?_
      have hSu_pos := hS_pos (u_of α) hu1
      calc (h : ℝ) * intVecNorm α.1.1 *
            ((1 / (h : ℝ)) * (φ i (u_of α) / ((Finset.univ.sup fun k ↦ Φ k (u_of α) : ℕ) : ℝ)))
          = (intVecNorm α.1.1 / ((Finset.univ.sup fun k ↦ Φ k (u_of α) : ℕ) : ℝ)) *
              φ i (u_of α) := by field_simp [hh_pos.ne', hSu_pos.ne']
        _ ≤ 1 * φ i (u_of α) := mul_le_mul_of_nonneg_right
            ((div_le_one hSu_pos).mpr hnorm_le) (hφ_pos i _).le
        _ = φ i (u_of α) := one_mul _
    intro hfin_u
    obtain ⟨U_max, hU_max⟩ := hfin_u.bddAbove
    refine hA ((finite_linearFormsWeight_lt hΦ_mono hΦ_top ((U_max : ℝ) + 1)).subset fun α hα ↦ ?_)
    have hu_le : u_of α ≤ U_max := hU_max (h_u_mem α hα)
    change linearFormsWeight Φ α < (U_max : ℝ) + 1
    rw [linearFormsWeight_def]
    exact (Nat.cast_le.mpr hu_le).trans_lt (lt_add_one _)

/-- Tuple `c₁⁻¹`-regularity of `linearFormsPsi φ Φ` along `u_n = M^n` (`1 < M`, `1 < c₁`). -/
theorem isTupleLambdaRegular_linearFormsPsi {d h : ℕ} (hh : 1 ≤ h)
    {φ : Fin d → ℕ → ℝ} {Φ : Fin h → ℕ → ℕ}
    (hφ_pos : ∀ i u, 0 < φ i u) (hφ_anti : ∀ i, Antitone (φ i))
    (hΦ_pos : ∀ k, ∀ u ≥ 1, 1 ≤ Φ k u) {M : ℕ} (hM : 1 < M) {c₁ : ℝ} (hc₁ : 1 < c₁)
    (hΦ_low : ∀ᶠ n in atTop, ∀ k, c₁ * (Φ k (M ^ n) : ℝ) ≤ (Φ k (M ^ (n + 1)) : ℝ)) :
    IsTupleLambdaRegular c₁⁻¹ (linearFormsPsi φ Φ) (fun n ↦ ((M ^ n : ℕ) : ℝ)) := by
  let k₀ : Fin h := ⟨0, hh⟩
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  refine isTupleLambdaRegular_iff.mpr ⟨inv_pos.mpr hc₁_pos, inv_lt_one_of_one_lt₀ hc₁, fun i ↦ ?_⟩
  rw [← Filter.eventually_atTop]
  filter_upwards [hΦ_low] with n hn
  have h1 : 1 ≤ M ^ n := Nat.one_le_pow n M (by omega)
  have h2 : 1 ≤ M ^ (n + 1) := Nat.one_le_pow (n + 1) M (by omega)
  rw [linearFormsPsi_natCast φ Φ i h1, linearFormsPsi_natCast φ Φ i h2]
  obtain ⟨k_m, _, hk_m⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨k₀, Finset.mem_univ k₀⟩
    fun k ↦ Φ k (M ^ n)
  have hS_n_pos : (0 : ℝ) < ((Finset.univ.sup fun k ↦ Φ k (M ^ n) : ℕ) : ℝ) := by
    have : 1 ≤ Finset.univ.sup fun k ↦ Φ k (M ^ n) :=
      (hΦ_pos k₀ _ h1).trans (Finset.le_sup (f := fun k ↦ Φ k (M ^ n)) (Finset.mem_univ k₀))
    exact_mod_cast (Nat.succ_le_iff.mp this)
  have hS_step : c₁ * ((Finset.univ.sup fun k ↦ Φ k (M ^ n) : ℕ) : ℝ) ≤
      ((Finset.univ.sup fun k ↦ Φ k (M ^ (n + 1)) : ℕ) : ℝ) := by
    have heq_m : ((Finset.univ.sup fun k ↦ Φ k (M ^ n) : ℕ) : ℝ) = (Φ k_m (M ^ n) : ℝ) := by
      simp [hk_m]
    rw [heq_m]
    exact (hn k_m).trans (Nat.cast_le.mpr
      (Finset.le_sup (f := fun k ↦ Φ k (M ^ (n + 1))) (Finset.mem_univ k_m)))
  have hS_n1_pos : (0 : ℝ) < ((Finset.univ.sup fun k ↦ Φ k (M ^ (n + 1)) : ℕ) : ℝ) :=
    (mul_pos hc₁_pos hS_n_pos).trans_le hS_step
  have hφ_le : φ i (M ^ (n + 1)) ≤ φ i (M ^ n) :=
    hφ_anti i (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))
  calc (1 / (h : ℝ)) * (φ i (M ^ (n + 1)) / ((Finset.univ.sup fun k ↦ Φ k (M ^ (n + 1)) : ℕ) : ℝ))
      ≤ (1 / (h : ℝ)) * (φ i (M ^ n) / (c₁ * ((Finset.univ.sup fun k ↦ Φ k (M ^ n) : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div₀ (hφ_pos i _).le hφ_le (mul_pos hc₁_pos hS_n_pos) hS_step) (by positivity)
    _ = c₁⁻¹ * ((1 / (h : ℝ)) *
          (φ i (M ^ n) / ((Finset.univ.sup fun k ↦ Φ k (M ^ n) : ℕ) : ℝ))) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv (φ i (M ^ n) / _)]; ring

private lemma exists_interior_subball_unitCube {h : ℕ} (y₀ : UnitCube h) {r : ℝ} (hr : 0 < r) :
    let r₁ : ℝ := min r 1
    let r' : ℝ := r₁ / 16
    ∃ y' : UnitCube h,
      Metric.ball y' r' ⊆ Metric.ball y₀ r ∧
      Metric.ball y' (2 * r') ⊆ unitCubeInterior h ∧
      unitCubeSubtypeMeasure h (Metric.ball y₀ r) ≤
        ENNReal.ofReal ((16 : ℝ) ^ h) * unitCubeSubtypeMeasure h (Metric.ball y' r') := by
  intro r₁ r'
  have hr₁_pos : 0 < r₁ := lt_min hr zero_lt_one
  have hr₁_le1 : r₁ ≤ 1 := min_le_right r 1
  have hr₁_ler : r₁ ≤ r := min_le_left r 1
  have hr'_pos : 0 < r' := by dsimp only [r']; positivity
  let z_val : Fin h → ℝ := fun k ↦
    if y₀.1 k ≤ 1 / 2 then y₀.1 k + r₁ / 4 else y₀.1 k - r₁ / 4
  have hz_icc : z_val ∈ Set.Icc (0 : Fin h → ℝ) 1 := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> simp only [z_val, Pi.zero_apply, Pi.one_apply] <;>
      split_ifs with hk
    · linarith [show 0 ≤ y₀.1 k from y₀.2.1 k]
    · linarith
    · linarith
    · linarith [show y₀.1 k ≤ 1 from y₀.2.2 k]
  let y' : UnitCube h := ⟨z_val, hz_icc⟩
  have hsub_r : Metric.ball y' r' ⊆ Metric.ball y₀ r := fun a ha ↦ by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hr]
    intro k
    have hak : |a.1 k - z_val k| < r' := by
      simpa [Real.dist_eq, y'] using (dist_pi_lt_iff hr'_pos).mp (Metric.mem_ball.mp ha) k
    have hzk : |z_val k - y₀.1 k| = r₁ / 4 := by
      dsimp only [z_val]
      split_ifs <;> [rw [add_sub_cancel_left]; rw [sub_sub_cancel_left, abs_neg]]
        <;> exact abs_of_pos (by positivity)
    rw [Real.dist_eq]
    calc |a.1 k - y₀.1 k| ≤ |a.1 k - z_val k| + |z_val k - y₀.1 k| := abs_sub_le _ _ _
      _ < r' + r₁ / 4 := add_lt_add_of_lt_of_le hak hzk.le
      _ < r := by dsimp only [r']; linarith
  have hsub_int : Metric.ball y' (2 * r') ⊆ unitCubeInterior h := fun a ha k ↦ by
    have hak : |a.1 k - z_val k| < 2 * r' := by
      simpa [Real.dist_eq, y'] using
        (dist_pi_lt_iff (mul_pos zero_lt_two hr'_pos)).mp (Metric.mem_ball.mp ha) k
    dsimp only [z_val] at hak; dsimp only [r'] at hak
    split_ifs at hak with hk
    · exact ⟨by linarith [show 0 ≤ y₀.1 k from y₀.2.1 k, (abs_lt.mp hak).1],
        by linarith [(abs_lt.mp hak).2]⟩
    · exact ⟨by linarith [(abs_lt.mp hak).1],
        by linarith [show y₀.1 k ≤ 1 from y₀.2.2 k, (abs_lt.mp hak).2]⟩
  have hvol_y' : unitCubeSubtypeMeasure h (Metric.ball y' r') = ENNReal.ofReal ((2 * r') ^ h) :=
    unitCubeSubtypeMeasure_ball_eq hr'_pos
      ((Metric.ball_subset_ball (by linarith)).trans hsub_int)
  have hvol_y₀ : unitCubeSubtypeMeasure h (Metric.ball y₀ r) ≤ ENNReal.ofReal ((2 * r₁) ^ h) := by
    rcases le_or_gt r 1 with hr1 | hr1
    · have hr₁_eq : r₁ = r := min_eq_left hr1
      rw [hr₁_eq, unitCubeSubtypeMeasure_apply]
      have himg : Subtype.val '' (Metric.ball y₀ r : Set (UnitCube h)) ⊆ Metric.ball y₀.1 r := by
        rintro _ ⟨a, ha, rfl⟩; exact ha
      exact (measure_mono himg).trans_eq <| by
        rw [Real.volume_pi_ball y₀.1 hr, Fintype.card_fin]
    · have hr₁_eq : r₁ = 1 := min_eq_right hr1.le
      rw [hr₁_eq]
      exact (prob_le_one (μ := unitCubeSubtypeMeasure h)).trans <| by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
  refine ⟨y', hsub_r, hsub_int, hvol_y₀.trans_eq ?_⟩
  rw [hvol_y', ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  congr 2; dsimp only [r']; ring

private lemma volume_strip_pi_le {d h : ℕ} (hh : 1 ≤ h) (y_val : Fin d → Fin h → ℝ)
    {r' : ℝ} (hr'_pos : 0 < r') {ρ_t : Fin d → ℝ} {P_n : ℝ}
    (hρt_pos : ∀ i, 0 < ρ_t i) (hρt_le1 : ∀ i, ρ_t i ≤ 1) (hPn_pos : 0 < P_n)
    (hρt_prod : ∏ i, ρ_t i = P_n⁻¹) {q : Fin h → ℤ} (hq_ne : q ≠ 0) :
    volume (Set.univ.pi fun i : Fin d ↦ Metric.ball (y_val i) r' ∩
      {a : Fin h → ℝ | ∃ p_i : ℤ, |∑ k, a k * (q k : ℝ) - (p_i : ℝ)| < ρ_t i}) ≤
      ENNReal.ofReal (((4 * (h : ℝ)) ^ d * (2 * r') ^ (d * h) +
        (20 : ℝ) ^ d * (2 * r') ^ (d * (h - 1)) * (intVecNorm q ^ d)⁻¹) * P_n⁻¹) := by
  have hnorm_pos : 0 < intVecNorm q := intVecNorm_pos_iff.mpr hq_ne
  rw [volume_pi_pi]
  have hcoord_le : ∀ i : Fin d,
      volume (Metric.ball (y_val i) r' ∩
        {a : Fin h → ℝ | ∃ p_i : ℤ, |∑ k, a k * (q k : ℝ) - (p_i : ℝ)| < ρ_t i}) ≤
      ENNReal.ofReal ((2 * (h : ℝ) * r' * intVecNorm q + 5) *
        (2 * r') ^ (h - 1) * (2 * ρ_t i / intVecNorm q)) := fun i ↦ by
    obtain ⟨P_set, hP_mem, hP_card⟩ :=
      exists_finset_int_covering_ball_strip (y_val i) hr'_pos hq_ne (hρt_pos i)
    have hP_cov : Metric.ball (y_val i) r' ∩
        {a : Fin h → ℝ | ∃ p_i : ℤ, |∑ k, a k * (q k : ℝ) - (p_i : ℝ)| < ρ_t i} ⊆
        ⋃ p_i ∈ P_set, Metric.ball (y_val i) r' ∩
          {a : Fin h → ℝ | |∑ k, a k * (q k : ℝ) - (p_i : ℝ)| < ρ_t i} := by
      rintro a ⟨ha_ball, p_i, ha_strip⟩
      exact Set.mem_biUnion (hP_mem p_i ⟨a, ha_ball, ha_strip⟩) ⟨ha_ball, ha_strip⟩
    have hfac_nn : 0 ≤ (2 * r') ^ (h - 1) * (2 * ρ_t i / intVecNorm q) :=
      mul_nonneg (by positivity) (div_nonneg (mul_nonneg zero_le_two (hρt_pos i).le) hnorm_pos.le)
    calc volume (Metric.ball (y_val i) r' ∩
          {a : Fin h → ℝ | ∃ p_i : ℤ, |∑ k, a k * (q k : ℝ) - (p_i : ℝ)| < ρ_t i})
        ≤ volume (⋃ p_i ∈ P_set, Metric.ball (y_val i) r' ∩
            {a : Fin h → ℝ | |∑ k, a k * (q k : ℝ) - (p_i : ℝ)| < ρ_t i}) := measure_mono hP_cov
      _ ≤ ∑ p_i ∈ P_set, volume (Metric.ball (y_val i) r' ∩
            {a : Fin h → ℝ | |∑ k, a k * (q k : ℝ) - (p_i : ℝ)| < ρ_t i}) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _p_i ∈ P_set, ENNReal.ofReal ((2 * r') ^ (h - 1) * (2 * ρ_t i / intVecNorm q)) :=
          Finset.sum_le_sum fun p_i _ ↦
            volume_ball_inter_strip_le hh hq_ne p_i (y_val i) hr'_pos (hρt_pos i)
      _ ≤ ENNReal.ofReal ((2 * (h : ℝ) * r' * intVecNorm q + 5) *
            (2 * r') ^ (h - 1) * (2 * ρ_t i / intVecNorm q)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (by linarith [hρt_le1 i]) hfac_nn)
  refine (Finset.prod_le_prod fun i _ ↦ hcoord_le i).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by
    have := hρt_pos i; positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have hprod_id : (∏ i : Fin d, ((2 * (h : ℝ) * r' * intVecNorm q + 5) *
      (2 * r') ^ (h - 1) * (2 * ρ_t i / intVecNorm q))) =
      (2 * (h : ℝ) * r' * intVecNorm q + 5) ^ d *
        ((2 : ℝ) ^ d * (2 * r') ^ (d * (h - 1)) * (intVecNorm q ^ d)⁻¹ * P_n⁻¹) := by
    simp_rw [div_eq_mul_inv,
      show ∀ i : Fin d, (2 * (h : ℝ) * r' * intVecNorm q + 5) * (2 * r') ^ (h - 1) *
        (2 * ρ_t i * (intVecNorm q)⁻¹) =
        ((2 * (h : ℝ) * r' * intVecNorm q + 5) * (2 * r') ^ (h - 1) * 2 *
          (intVecNorm q)⁻¹) * ρ_t i by intro _; ring]
    rw [Finset.prod_mul_distrib, hρt_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [mul_pow, ← pow_mul, mul_comm (h - 1) d, inv_pow]; ring
  rw [hprod_id]
  have hpow_split := add_pow_le_two_mul_pow_add d
    (mul_nonneg (by positivity) hnorm_pos.le : 0 ≤ 2 * (h : ℝ) * r' * intVecNorm q)
    (by norm_num : (0 : ℝ) ≤ 5)
  refine (mul_le_mul_of_nonneg_right hpow_split (by positivity)).trans_eq ?_
  have hdh : d + d * (h - 1) = d * h := by
    cases h with
    | zero => omega
    | succ h' => simp [Nat.mul_succ, Nat.add_comm]
  have hnorm_d_ne : intVecNorm q ^ d ≠ 0 := (pow_pos hnorm_pos d).ne'
  have hr'_pow : (2 : ℝ) ^ d * (4 * (h : ℝ) * r' * intVecNorm q) ^ d *
      (2 * r') ^ (d * (h - 1)) * (intVecNorm q ^ d)⁻¹ =
      (4 * (h : ℝ)) ^ d * (2 * r') ^ (d * h) := by
    have h4 : (4 * (h : ℝ) * r' * intVecNorm q) ^ d =
        (4 * (h : ℝ)) ^ d * r' ^ d * intVecNorm q ^ d := by rw [mul_pow, mul_pow]
    have h2r' : (2 : ℝ) ^ d * r' ^ d = (2 * r') ^ d := (mul_pow 2 r' d).symm
    calc (2 : ℝ) ^ d * (4 * (h : ℝ) * r' * intVecNorm q) ^ d *
          (2 * r') ^ (d * (h - 1)) * (intVecNorm q ^ d)⁻¹
        = (4 * (h : ℝ)) ^ d * (((2 : ℝ) ^ d * r' ^ d) * (2 * r') ^ (d * (h - 1))) *
            (intVecNorm q ^ d * (intVecNorm q ^ d)⁻¹) := by rw [h4]; ring
      _ = (4 * (h : ℝ)) ^ d * (2 * r') ^ (d * h) := by
          rw [h2r', mul_inv_cancel₀ hnorm_d_ne, mul_one, ← pow_add, hdh]
  have h20 : (2 * 5 : ℝ) ^ d * ((2 : ℝ) ^ d * (2 * r') ^ (d * (h - 1))) =
      (20 : ℝ) ^ d * (2 * r') ^ (d * (h - 1)) := by rw [← mul_assoc, ← mul_pow]; norm_num
  rw [show 2 * (2 * (h : ℝ) * r' * intVecNorm q) = 4 * (h : ℝ) * r' * intVecNorm q by ring]
  calc ((4 * (h : ℝ) * r' * intVecNorm q) ^ d + (2 * 5 : ℝ) ^ d) *
        ((2 : ℝ) ^ d * (2 * r') ^ (d * (h - 1)) * (intVecNorm q ^ d)⁻¹ * P_n⁻¹)
      = ((2 : ℝ) ^ d * (4 * (h : ℝ) * r' * intVecNorm q) ^ d *
          (2 * r') ^ (d * (h - 1)) * (intVecNorm q ^ d)⁻¹ +
          (2 * 5 : ℝ) ^ d * ((2 : ℝ) ^ d * (2 * r') ^ (d * (h - 1))) *
            (intVecNorm q ^ d)⁻¹) * P_n⁻¹ := by ring
    _ = ((4 * (h : ℝ)) ^ d * (2 * r') ^ (d * h) +
          (20 : ℝ) ^ d * (2 * r') ^ (d * (h - 1)) * (intVecNorm q ^ d)⁻¹) * P_n⁻¹ := by
        rw [hr'_pow, h20]

/-- **Rectangular ubiquity for systems of linear forms**: under `1 ≤ d`, `1 ≤ h`, positive target
functions `φ i → 0`, monotone `Φ k ≥ 1` with lower `M`-adic growth factor `c₁ > 1` (`M > 1`), and
`∀ᶠ u in atTop, (∏_i φ_i(u)) (∏_k Φ_k(u)) ≤ 1`, there exists a lag `s ≥ 1` such that with
`ℓ n = M ^ (n - s)` and `u n = M ^ n`, `ℓ → ∞`, `ℓ ≤ u`, and `linearFormsResonantSet d h` is
rectangularly ubiquitous with respect to the water-filled radius `linearFormsRho φ Φ`. -/
theorem isRectUbiquitous_linearForms {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    {φ : Fin d → ℕ → ℝ} {Φ : Fin h → ℕ → ℕ}
    (hφ_pos : ∀ i u, 0 < φ i u) (hφ_zero : ∀ i, Tendsto (φ i) atTop (𝓝 0))
    (hΦ_pos : ∀ k, ∀ u ≥ 1, 1 ≤ Φ k u) (hΦ_mono : ∀ k, MonotoneOn (Φ k) (Set.Ici 1))
    {M : ℕ} (hM : 1 < M) {c₁ : ℝ} (hc₁ : 1 < c₁)
    (hΦ_low : ∀ᶠ n in atTop, ∀ k, c₁ * (Φ k (M ^ n) : ℝ) ≤ (Φ k (M ^ (n + 1)) : ℝ))
    (hg2 : ∀ᶠ u in atTop, (∏ i, φ i u) * (∏ k, (Φ k u : ℝ)) ≤ 1) :
    ∃ s : ℕ, 1 ≤ s ∧
      let ℓ : ℕ → ℝ := fun n ↦ ((M ^ (n - s) : ℕ) : ℝ)
      let u : ℕ → ℝ := fun n ↦ ((M ^ n : ℕ) : ℝ)
      Tendsto ℓ atTop atTop ∧ (∀ n, ℓ n ≤ u n) ∧
        IsRectUbiquitous (fun _ : Fin d ↦ unitCubeSubtypeMeasure h)
          (linearFormsResonantSet d h) (linearFormsWeight Φ) (linearFormsRho φ Φ) ℓ u := by
  classical
  have hΦ_top : ∀ k, Tendsto (Φ k) atTop atTop := fun k ↦
    tendsto_phi_atTop_of_geom_growth hΦ_pos hΦ_mono hM hc₁ hΦ_low k
  let K : ℕ := linearFormsCutoff d h
  have hK_ge2 : 2 ≤ K := by dsimp only [K]; rw [linearFormsCutoff_def]; omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hc₁).eventually_gt_atTop (K : ℝ))
  let s : ℕ := max 1 s₀
  have hs1 : 1 ≤ s := le_max_left 1 s₀
  have hc₁_s : (K : ℝ) < c₁ ^ s := hs₀ s (le_max_right 1 s₀)
  let ℓ : ℕ → ℝ := fun n ↦ ((M ^ (n - s) : ℕ) : ℝ)
  let u : ℕ → ℝ := fun n ↦ ((M ^ n : ℕ) : ℝ)
  have hℓ_top : Tendsto ℓ atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      ((tendsto_pow_atTop_atTop_of_one_lt hM).comp (tendsto_sub_atTop_nat s))
  have hℓ_le_u : ∀ n, ℓ n ≤ u n := fun n ↦
    Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) (Nat.sub_le n s))
  refine ⟨s, hs1, hℓ_top, hℓ_le_u, ?_⟩
  let μ : Fin d → Measure (UnitCube h) := fun _ ↦ unitCubeSubtypeMeasure h
  let c_ub : ℝ := (2 * (16 : ℝ) ^ (d * h))⁻¹
  refine isRectUbiquitous_iff.mpr ⟨c_ub, by positivity, fun x r hr ↦ ?_⟩
  let r₁ : ℝ := min r 1
  let r' : ℝ := r₁ / 16
  have hr'_pos : 0 < r' := by dsimp only [r', r₁]; positivity
  have hy'_ex : ∀ i : Fin d, ∃ y'_i : UnitCube h,
      Metric.ball y'_i r' ⊆ Metric.ball (x i) r ∧
      Metric.ball y'_i (2 * r') ⊆ unitCubeInterior h ∧
      unitCubeSubtypeMeasure h (Metric.ball (x i) r) ≤
        ENNReal.ofReal ((16 : ℝ) ^ h) * unitCubeSubtypeMeasure h (Metric.ball y'_i r') :=
    fun i ↦ exists_interior_subball_unitCube (x i) hr
  choose y' hy'_sub hy'_int hy'_vol using hy'_ex
  have hB'_sub : Metric.ball y' r' ⊆ Metric.ball x r := by
    rw [ball_eq_rectBall hr'_pos, ball_eq_rectBall hr]
    intro A hA; rw [mem_rectBall_iff] at hA ⊢; exact fun i ↦ hy'_sub i (hA i)
  have hB'_vol : Measure.pi μ (Metric.ball y' r') = ENNReal.ofReal ((2 * r') ^ (d * h)) := by
    rw [ball_eq_rectBall hr'_pos, measure_pi_rectBall]
    have hcoord : ∀ i : Fin d, μ i (Metric.ball (y' i) r') = ENNReal.ofReal ((2 * r') ^ h) :=
      fun i ↦ unitCubeSubtypeMeasure_ball_eq hr'_pos
        ((Metric.ball_subset_ball (by linarith)).trans (hy'_int i))
    simp_rw [hcoord]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm h d]
  have hB_le_B' : Measure.pi μ (Metric.ball x r) ≤
      ENNReal.ofReal ((16 : ℝ) ^ (d * h)) * Measure.pi μ (Metric.ball y' r') := by
    rw [ball_eq_rectBall hr, measure_pi_rectBall, ball_eq_rectBall hr'_pos, measure_pi_rectBall]
    calc (∏ i : Fin d, μ i (Metric.ball (x i) r))
        ≤ ∏ i : Fin d, (ENNReal.ofReal ((16 : ℝ) ^ h) * μ i (Metric.ball (y' i) r')) :=
          Finset.prod_le_prod fun i _ ↦ hy'_vol i
      _ = ENNReal.ofReal ((16 : ℝ) ^ (d * h)) * ∏ i : Fin d, μ i (Metric.ball (y' i) r') := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm h d]
  obtain ⟨n_low, hn_low⟩ := Filter.eventually_atTop.mp hΦ_low
  have hφ_le1_ev : ∀ᶠ u_m in atTop, ∀ i : Fin d, φ i u_m ≤ 1 :=
    Filter.eventually_all.mpr fun i ↦ (hφ_zero i).eventually (ge_mem_nhds zero_lt_one)
  have hMn_top : Tendsto (fun n : ℕ ↦ M ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hM
  have hQK_ev : ∀ᶠ n in atTop, ∀ k : Fin h, K ≤ Φ k (M ^ n) :=
    Filter.eventually_all.mpr fun k ↦ ((hΦ_top k).comp hMn_top).eventually_ge_atTop K
  let h_ne : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh⟩, Finset.mem_univ _⟩
  let Q_min_n (n : ℕ) : ℕ := Finset.univ.inf' h_ne fun k ↦ Φ k (M ^ n)
  have hQmin_top : Tendsto Q_min_n atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro B
    obtain ⟨N_B, hN_B⟩ := Filter.eventually_atTop.mp
      (Filter.eventually_all.mpr fun k ↦ ((hΦ_top k).comp hMn_top).eventually_ge_atTop B)
    exact ⟨N_B, fun n hn ↦ (Finset.le_inf'_iff h_ne _).mpr fun k _ ↦ hN_B n hn k⟩
  have h_rho_lt_ev : ∀ᶠ n in atTop,
      (K : ℝ) / ((Finset.univ.sup fun k ↦ Φ k (M ^ n) : ℕ) : ℝ) < r' := by
    have hS_n_top : Tendsto (fun n : ℕ ↦ ((Finset.univ.sup fun k ↦ Φ k (M ^ n) : ℕ) : ℝ))
        atTop atTop :=
      tendsto_atTop_mono (fun n ↦ Nat.cast_le.mpr
        ((Finset.inf'_le _ (Finset.mem_univ ⟨0, hh⟩)).trans
        (Finset.le_sup (f := fun k ↦ Φ k (M ^ n)) (Finset.mem_univ ⟨0, hh⟩))))
        (tendsto_natCast_atTop_atTop.comp hQmin_top)
    have hlim0 : Tendsto (fun n : ℕ ↦ (K : ℝ) *
        (((Finset.univ.sup fun k ↦ Φ k (M ^ n) : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hS_n_top).const_mul (K : ℝ)
    exact (hlim0.eventually (gt_mem_nhds hr'_pos)).mono fun n hn ↦ by rwa [div_eq_mul_inv]
  let C_t2 : ℝ := (h : ℝ) * 2 * (3 : ℝ) ^ h * (20 : ℝ) ^ d * (2 * r') ^ (d * (h - 1))
  have ht2_ev : ∀ᶠ n in atTop,
      C_t2 * (Real.sqrt (Q_min_n n : ℝ))⁻¹ ≤ (1 / 4 : ℝ) * (2 * r') ^ (d * h) := by
    have hsq_zero : Tendsto (fun n : ℕ ↦ C_t2 * (Real.sqrt (Q_min_n n : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hQmin_top))).const_mul C_t2
    exact hsq_zero.eventually (ge_mem_nhds (by positivity : 0 < (1 / 4 : ℝ) * (2 * r') ^ (d * h)))
  have hall_ev := (eventually_ge_atTop (n_low + s)).and
    (((hMn_top.eventually hφ_le1_ev).and (hMn_top.eventually hg2)).and
      (hQK_ev.and (h_rho_lt_ev.and ht2_ev)))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hall_ev
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hn_ls, ⟨hφ1_n, hg2_n⟩, hQK_n, hrho_lt_n, ht2_n⟩ := hn₀ n hn
  have hu_ge1 : 1 ≤ M ^ n := Nat.one_le_pow n M (by omega)
  let Q (k : Fin h) : ℕ := Φ k (M ^ n)
  have hQ_ge1 : ∀ k, 1 ≤ Q k := fun k ↦ hΦ_pos k (M ^ n) hu_ge1
  let P_n : ℝ := ∏ k : Fin h, (Q k : ℝ)
  have hPn_ge1 : 1 ≤ P_n := Finset.one_le_prod₀ fun k _ ↦ by exact_mod_cast hQ_ge1 k
  have hPn_pos : 0 < P_n := zero_lt_one.trans_le hPn_ge1
  have hprod_le : (∏ i, φ i (M ^ n)) ≤ P_n⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hPn_pos]; exact hg2_n
  obtain ⟨hrt_pos, _, hrt_le1, hrt_prod⟩ :=
    waterFillVec_spec hd (fun i ↦ hφ_pos i (M ^ n)) hφ1_n hprod_le (inv_le_one_of_one_le₀ hPn_ge1)
  let ρ_t (i : Fin d) : ℝ := linearFormsRhoTilde φ Φ i (M ^ n)
  have hρt_pos : ∀ i, 0 < ρ_t i := hrt_pos
  have hρt_le1 : ∀ i, ρ_t i ≤ 1 := hrt_le1
  have hρt_prod : ∏ i, ρ_t i = P_n⁻¹ := hrt_prod
  -- Step 1: Lower bound on `Φ k (M ^ n) / K > Φ k (M ^ (n - s))`
  have hΦ_lag : ∀ k : Fin h, (Φ k (M ^ (n - s)) : ℝ) < (Q k : ℝ) / (K : ℝ) := fun k ↦ by
    have hiter : ∀ m : ℕ, c₁ ^ m * (Φ k (M ^ (n - s)) : ℝ) ≤ (Φ k (M ^ (n - s + m)) : ℝ) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        calc c₁ ^ (m + 1) * (Φ k (M ^ (n - s)) : ℝ)
            = c₁ * (c₁ ^ m * (Φ k (M ^ (n - s)) : ℝ)) := by rw [pow_succ', mul_assoc]
          _ ≤ c₁ * (Φ k (M ^ (n - s + m)) : ℝ) :=
              mul_le_mul_of_nonneg_left ih (zero_le_one.trans hc₁.le)
          _ ≤ (Φ k (M ^ (n - s + (m + 1))) : ℝ) := by
              rw [← Nat.add_assoc]; exact hn_low (n - s + m) (by omega) k
    have hs_eq : n - s + s = n := by omega
    have h1 := hiter s; rw [hs_eq] at h1
    have hΦ_ns_pos : (0 : ℝ) < (Φ k (M ^ (n - s)) : ℝ) := by
      exact_mod_cast hΦ_pos k _ (Nat.one_le_pow _ _ (by omega))
    have hlt_mul : (K : ℝ) * (Φ k (M ^ (n - s)) : ℝ) < (Q k : ℝ) :=
      (mul_lt_mul_of_pos_right hc₁_s hΦ_ns_pos).trans_le h1
    exact (lt_div_iff₀ hK_pos).mpr (by rwa [mul_comm])
  -- Step 2: Cover `B' = Metric.ball y' r'` by stage-`n` thickened hyperplanes and small-`q` strips
  let StageSet : Set (Fin d → UnitCube h) :=
    ⋃ α ∈ rectStageIndex (linearFormsWeight Φ) ℓ u n,
      rectNeighborhood (linearFormsResonantSet d h α) (fun i ↦ linearFormsRho φ Φ i (u n))
  let BadQ (j : Fin h) : Finset (Fin h → ℤ) :=
    (Fintype.piFinset fun k : Fin h ↦
      Finset.Icc (-((if k = j then Q j / K else Q k : ℕ) : ℤ))
        ((if k = j then Q j / K else Q k : ℕ) : ℤ)).filter (· ≠ 0)
  let StripCoord (q : Fin h → ℤ) (i : Fin d) : Set (Fin h → ℝ) :=
    Metric.ball (y' i).1 r' ∩
      {a : Fin h → ℝ | ∃ p_i : ℤ, |∑ k, a k * (q k : ℝ) - (p_i : ℝ)| < ρ_t i}
  let I₂_real : Set (Fin d → Fin h → ℝ) :=
    ⋃ (j : Fin h) (q ∈ BadQ j), Set.univ.pi (StripCoord q)
  let emb : (Fin d → UnitCube h) → (Fin d → Fin h → ℝ) := fun A i ↦ (A i).1
  have hcov_B' : Metric.ball y' r' ⊆
      (Metric.ball y' r' ∩ StageSet) ∪ (Metric.ball y' r' ∩ emb ⁻¹' I₂_real) := by
    intro A hA_B'
    obtain ⟨q, p, hq_ne, hlin, hq_le⟩ := exists_ne_zero_int_linear_forms_lt
      (Nat.pos_of_ne_zero (by omega)) (Nat.pos_of_ne_zero (by omega))
      (fun i k ↦ (A i).1 k) ρ_t (fun k ↦ (Q k : ℝ)) hρt_pos hρt_le1
      (fun k ↦ by exact_mod_cast hQ_ge1 k)
      (by rw [hρt_prod, inv_mul_cancel₀ hPn_pos.ne'])
    by_cases hgood : ∀ k : Fin h, ((Q k / K : ℕ) : ℝ) < |(q k : ℝ)|
    · refine Or.inl ⟨hA_B', ?_⟩
      have hp_bound : ∀ i : Fin d,
          (p i).natAbs ≤ h * (Finset.univ.sup fun k ↦ (q k).natAbs) := fun i ↦ by
        have hdot_le : |∑ k, (A i).1 k * (q k : ℝ)| ≤ (h : ℝ) * intVecNorm q := by
          calc |∑ k, (A i).1 k * (q k : ℝ)|
              ≤ ∑ k, |(A i).1 k * (q k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : Fin h, (1 : ℝ) * intVecNorm q := Finset.sum_le_sum fun k _ ↦ by
                rw [abs_mul, abs_of_nonneg ((A i).2.1 k)]
                exact mul_le_mul ((A i).2.2 k) (abs_coord_le_intVecNorm q k)
                  (abs_nonneg _) zero_le_one
            _ = (h : ℝ) * intVecNorm q := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
        have hp_lt : |(p i : ℝ)| < (h : ℝ) * intVecNorm q + 1 := by
          have h1 := hlin i
          have h2 := hρt_le1 i
          rw [abs_lt] at h1 ⊢
          constructor <;> linarith [(abs_le.mp hdot_le).1, (abs_le.mp hdot_le).2]
        rw [intVecNorm_eq_sup_natAbs hh q, ← Int.cast_abs, Int.abs_eq_natAbs] at hp_lt
        have hp_z : ((p i).natAbs : ℕ) < h * (Finset.univ.sup fun k ↦ (q k).natAbs) + 1 := by
          exact_mod_cast hp_lt
        omega
      let α : LinearFormsResonantIdx d h := ⟨(q, p), hq_ne, hp_bound⟩
      have hα_stage : α ∈ rectStageIndex (linearFormsWeight Φ) ℓ u n := by
        rw [mem_rectStageIndex_iff, linearFormsWeight_def]
        refine ⟨?_, ?_⟩
        · let k₀ : Fin h := ⟨0, hh⟩
          have hk₀_gt : Φ k₀ (M ^ (n - s)) < posIntAbs (q k₀) := by
            have h1 := hΦ_lag k₀
            have hdiv_lt : (Q k₀ : ℝ) / (K : ℝ) < ((Q k₀ / K : ℕ) + 1 : ℝ) := by
              rw [div_lt_iff₀ hK_pos]
              have hnat : Q k₀ < (Q k₀ / K + 1) * K := by
                have h1 := Nat.div_add_mod (Q k₀) K
                have h2 := Nat.mod_lt (Q k₀) (Nat.zero_lt_of_lt hK_ge2)
                rw [Nat.add_one_mul, mul_comm]; omega
              simpa [Nat.cast_mul, Nat.cast_add] using (Nat.cast_lt (α := ℝ)).mpr hnat
            have hqk_int : Q k₀ / K + 1 ≤ (q k₀).natAbs := by
              have hg := hgood k₀
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hg
              exact Nat.succ_le_of_lt (Nat.cast_lt.mp hg)
            have hlt_r : (Φ k₀ (M ^ (n - s)) : ℝ) < ((q k₀).natAbs : ℝ) :=
              (h1.trans hdiv_lt).trans_le (by exact_mod_cast hqk_int)
            exact (Nat.cast_lt.mp hlt_r).trans_le (natAbs_le_posIntAbs _)
          have hgen_gt : M ^ (n - s) < phiGenInv (Φ k₀) (posIntAbs (q k₀)) :=
            lt_of_not_ge fun hle ↦ not_le.mpr hk₀_gt
              ((phiGenInv_le_iff (hΦ_mono k₀) (hΦ_top k₀)
                (Nat.one_le_pow _ _ (by omega))).mp hle)
          exact Nat.cast_le.mpr (hgen_gt.le.trans
            (Finset.le_sup (f := fun k ↦ phiGenInv (Φ k) (posIntAbs (q k))) (Finset.mem_univ k₀)))
        · refine Nat.cast_le.mpr (Finset.sup_le fun k _ ↦
            (phiGenInv_le_iff (hΦ_mono k) (hΦ_top k) hu_ge1).mpr ?_)
          rw [posIntAbs_def, max_le_iff]
          refine ⟨hQ_ge1 k, ?_⟩
          have hk := hq_le k
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hk
          exact_mod_cast hk
      refine Set.mem_biUnion hα_stage (mem_rectNeighborhood_iff.mpr fun i ↦ ?_)
      have hS_le_Knorm : ((Finset.univ.sup Q : ℕ) : ℝ) ≤ (K : ℝ) * intVecNorm q := by
        obtain ⟨k_m, _, hk_m⟩ := Finset.exists_mem_eq_sup Finset.univ h_ne Q
        have hg := hgood k_m
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hg
        have h1 : Q k_m / K + 1 ≤ (q k_m).natAbs := Nat.succ_le_of_lt (Nat.cast_lt.mp hg)
        have h2 : Q k_m ≤ K * (q k_m).natAbs := by
          have hlt_K : Q k_m < K * (Q k_m / K + 1) := by
            have hd1 := Nat.div_add_mod (Q k_m) K
            have hd2 := Nat.mod_lt (Q k_m) (Nat.zero_lt_of_lt hK_ge2)
            rw [Nat.mul_add_one]; omega
          exact hlt_K.le.trans (Nat.mul_le_mul_left K h1)
        calc ((Finset.univ.sup Q : ℕ) : ℝ) = (Q k_m : ℝ) := by simp [hk_m]
          _ ≤ (K : ℝ) * ((q k_m).natAbs : ℝ) := by exact_mod_cast h2
          _ ≤ (K : ℝ) * intVecNorm q := by
              rw [intVecNorm_eq_sup_natAbs hh q]
              exact mul_le_mul_of_nonneg_left
                (Nat.cast_le.mpr (Finset.le_sup (f := fun k ↦ (q k).natAbs) (Finset.mem_univ k_m)))
                hK_pos.le
      have hS_pos_n : (0 : ℝ) < ((Finset.univ.sup Q : ℕ) : ℝ) := by
        let k₀ : Fin h := ⟨0, hh⟩
        exact_mod_cast (hQ_ge1 k₀).trans (Finset.le_sup (f := Q) (Finset.mem_univ k₀))
      have hρ_pos_i : 0 < linearFormsRho φ Φ i (u n) := by
        rw [linearFormsRho_natCast φ Φ i hu_ge1]
        exact div_pos (mul_pos hK_pos (hρt_pos i)) hS_pos_n
      have hρ_lt_r' : linearFormsRho φ Φ i (u n) < r' := by
        rw [linearFormsRho_natCast φ Φ i hu_ge1]
        refine (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right hK_pos.le (hρt_le1 i)) hS_pos_n.le).trans_lt hrho_lt_n
      have hdot_lt : |∑ k, (A i).1 k * (q k : ℝ) - (p i : ℝ)| <
          intVecNorm q * linearFormsRho φ Φ i (u n) := by
        refine (hlin i).trans_le ?_
        rw [linearFormsRho_natCast φ Φ i hu_ge1, mul_div_assoc']
        exact (le_div_iff₀ hS_pos_n).mpr <| by
          calc ρ_t i * ((Finset.univ.sup Q : ℕ) : ℝ)
              ≤ ρ_t i * ((K : ℝ) * intVecNorm q) :=
                mul_le_mul_of_nonneg_left hS_le_Knorm (hρt_pos i).le
            _ = intVecNorm q * ((K : ℝ) * ρ_t i) := by ring
      have hth_real := mem_thickening_affineHyperplane_of_abs_dot_sub_lt hρ_pos_i hq_ne hdot_lt
      obtain ⟨b, hb_hyp, hab⟩ := Metric.mem_thickening_iff.mp hth_real
      have hAi_B' : A i ∈ Metric.ball (y' i) r' :=
        Metric.mem_ball.mpr ((dist_pi_lt_iff hr'_pos).mp (Metric.mem_ball.mp hA_B') i)
      have hb_2r' : b ∈ Metric.ball (y' i).1 (2 * r') := by
        rw [Metric.mem_ball] at hAi_B' ⊢
        rw [Subtype.dist_eq] at hAi_B'
        linarith [dist_triangle b (A i).1 (y' i).1, dist_comm b (A i).1]
      have hb_ioo := ball_val_subset_Ioo_of_subset_unitCubeInterior
        (mul_pos zero_lt_two hr'_pos) (hy'_int i) hb_2r'
      have hb_icc : b ∈ Set.Icc (0 : Fin h → ℝ) 1 :=
        ⟨fun k ↦ (hb_ioo k (Set.mem_univ k)).1.le, fun k ↦ (hb_ioo k (Set.mem_univ k)).2.le⟩
      exact Metric.mem_thickening_iff.mpr ⟨⟨b, hb_icc⟩, hb_hyp, hab⟩
    · push Not at hgood
      obtain ⟨j, hj_le⟩ := hgood
      refine Or.inr ⟨hA_B', Set.mem_iUnion.mpr ⟨j, Set.mem_biUnion (x := q) ?_ fun i _ ↦ ?_⟩⟩
      · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k ↦ ?_, hq_ne⟩
        refine Finset.mem_Icc.mpr (abs_le.mp ?_)
        split_ifs with hkj
        · subst hkj
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hj_le
          have h1 : (q k).natAbs ≤ Q k / K := Nat.cast_le.mp hj_le
          simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr h1
        · have hk := hq_le k
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hk
          have h1 : (q k).natAbs ≤ Q k := Nat.cast_le.mp hk
          simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr h1
      · exact ⟨Metric.mem_ball.mpr ((dist_pi_lt_iff hr'_pos).mp (Metric.mem_ball.mp hA_B') i),
          p i, hlin i⟩
  -- Step 3: Upper-bound `Measure.pi μ (Metric.ball y' r' ∩ emb ⁻¹' I₂_real)` by `1/2 * vol(B')`
  have hI₂_meas : MeasurableSet I₂_real := by
    refine MeasurableSet.iUnion fun j ↦ (Finset.measurableSet_biUnion _ fun q _ ↦
      MeasurableSet.univ_pi fun i ↦ Metric.isOpen_ball.measurableSet.inter ?_)
    have heq_p : {a : Fin h → ℝ | ∃ p_i : ℤ, |∑ k, a k * (q k : ℝ) - (p_i : ℝ)| < ρ_t i} =
        ⋃ p_i : ℤ, {a : Fin h → ℝ | |∑ k, a k * (q k : ℝ) - (p_i : ℝ)| < ρ_t i} := by ext a; simp
    rw [heq_p]
    exact MeasurableSet.iUnion fun p_i ↦
      (isOpen_Iio.preimage (by fun_prop : Continuous fun a : Fin h → ℝ ↦
        |∑ k, a k * (q k : ℝ) - (p_i : ℝ)|)).measurableSet
  have hI₂_sub_pre : Metric.ball y' r' ∩ emb ⁻¹' I₂_real ⊆ emb ⁻¹' I₂_real := Set.inter_subset_right
  have hvol_q : ∀ q : Fin h → ℤ, q ≠ 0 →
      volume (Set.univ.pi (StripCoord q)) ≤
        ENNReal.ofReal (((4 * (h : ℝ)) ^ d * (2 * r') ^ (d * h) +
          (20 : ℝ) ^ d * (2 * r') ^ (d * (h - 1)) * (intVecNorm q ^ d)⁻¹) * P_n⁻¹) :=
    fun q hq_ne ↦ volume_strip_pi_le hh (fun i ↦ (y' i).1) hr'_pos hρt_pos hρt_le1 hPn_pos
      hρt_prod hq_ne
  have hBadQ_card : ∀ j : Fin h, ((BadQ j).card : ℝ) ≤ (3 : ℝ) ^ h / (K : ℝ) * P_n := fun j ↦ by
    have hqj_ge1 : 1 ≤ Q j / K := Nat.div_pos (hQK_n j) (Nat.zero_lt_of_lt hK_ge2)
    let Q_j : Fin h → ℕ := fun k ↦ if k = j then Q j / K else Q k
    have hcf : (BadQ j).card ≤
        (Fintype.piFinset fun k : Fin h ↦ Finset.Icc (-(Q_j k : ℤ)) (Q_j k)).card :=
      Finset.card_filter_le _ _
    have h1 := (Nat.cast_le.mpr hcf).trans
      (card_intBox_le Q_j fun k ↦ by
        dsimp only [Q_j]; split_ifs with hkj <;> [exact hqj_ge1; exact hQ_ge1 k])
    refine h1.trans ?_
    have hprod_le_j : (∏ k : Fin h, ((if k = j then Q j / K else Q k : ℕ) : ℝ)) ≤
        P_n / (K : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have h_eq_P : P_n = (Q j : ℝ) * ∏ k ∈ Finset.univ.erase j, (Q k : ℝ) :=
        (Finset.mul_prod_erase Finset.univ (fun k ↦ (Q k : ℝ)) (Finset.mem_univ j)).symm
      rw [h_eq_P, mul_div_right_comm]
      simp only [↓reduceIte]
      have herase : (∏ k ∈ Finset.univ.erase j,
          ((if k = j then Q j / K else Q k : ℕ) : ℝ)) =
          ∏ k ∈ Finset.univ.erase j, (Q k : ℝ) :=
        Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
      rw [herase]
      exact mul_le_mul_of_nonneg_right (Nat.cast_div_le)
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    calc (3 : ℝ) ^ h * ∏ k : Fin h, ((if k = j then Q j / K else Q k : ℕ) : ℝ)
        ≤ (3 : ℝ) ^ h * (P_n / (K : ℝ)) := mul_le_mul_of_nonneg_left hprod_le_j (by positivity)
      _ = (3 : ℝ) ^ h / (K : ℝ) * P_n := by ring
  let AllQ : Finset (Fin h → ℤ) :=
    (Fintype.piFinset fun k : Fin h ↦ Finset.Icc (-(Q k : ℤ)) (Q k)).filter (· ≠ 0)
  have hBadQ_sub : ∀ j : Fin h, BadQ j ⊆ AllQ := fun j q hq ↦ by
    obtain ⟨hq_pi, hq_ne⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k ↦ ?_, hq_ne⟩
    have hk := Fintype.mem_piFinset.mp hq_pi k
    split_ifs at hk with hkj
    · subst hkj
      have hdiv_le : ((Q k / K : ℕ) : ℤ) ≤ (Q k : ℤ) := Int.ofNat_le.mpr (Nat.div_le_self _ _)
      exact Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hk).1],
        (Finset.mem_Icc.mp hk).2.trans hdiv_le⟩
    · exact hk
  have hI₂_vol_le : volume I₂_real ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (2 * r') ^ (d * h)) := by
    calc volume I₂_real
        ≤ ∑ j : Fin h, volume (⋃ q ∈ BadQ j, Set.univ.pi (StripCoord q)) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ j : Fin h, ∑ q ∈ BadQ j, volume (Set.univ.pi (StripCoord q)) :=
          Finset.sum_le_sum fun j _ ↦ measure_biUnion_finset_le _ _
      _ ≤ ∑ j : Fin h, ∑ q ∈ BadQ j,
            ENNReal.ofReal (((4 * (h : ℝ)) ^ d * (2 * r') ^ (d * h) +
              (20 : ℝ) ^ d * (2 * r') ^ (d * (h - 1)) * (intVecNorm q ^ d)⁻¹) * P_n⁻¹) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun q hq ↦
            hvol_q q (Finset.mem_filter.mp hq).2
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (2 * r') ^ (d * h)) := by
          have hsum_in : ∀ j : Fin h,
              (∑ q ∈ BadQ j, ENNReal.ofReal (((4 * (h : ℝ)) ^ d * (2 * r') ^ (d * h) +
                (20 : ℝ) ^ d * (2 * r') ^ (d * (h - 1)) * (intVecNorm q ^ d)⁻¹) * P_n⁻¹)) =
              ENNReal.ofReal (∑ q ∈ BadQ j, (((4 * (h : ℝ)) ^ d * (2 * r') ^ (d * h) +
                (20 : ℝ) ^ d * (2 * r') ^ (d * (h - 1)) * (intVecNorm q ^ d)⁻¹) * P_n⁻¹)) :=
            fun j ↦ (ENNReal.ofReal_sum_of_nonneg fun q _ ↦ by
              have := intVecNorm_nonneg q; positivity).symm
          simp_rw [hsum_in]
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun q _ ↦ by
            have := intVecNorm_nonneg q; positivity]
          refine ENNReal.ofReal_le_ofReal ?_
          have hj_bound : ∀ j : Fin h,
              (∑ q ∈ BadQ j, (((4 * (h : ℝ)) ^ d * (2 * r') ^ (d * h) +
                (20 : ℝ) ^ d * (2 * r') ^ (d * (h - 1)) * (intVecNorm q ^ d)⁻¹) * P_n⁻¹)) ≤
              ((3 : ℝ) ^ h / (K : ℝ)) * (4 * (h : ℝ)) ^ d * (2 * r') ^ (d * h) +
                2 * (3 : ℝ) ^ h * (20 : ℝ) ^ d * (2 * r') ^ (d * (h - 1)) *
                  (Real.sqrt (Q_min_n n : ℝ))⁻¹ := fun j ↦ by
            simp_rw [add_mul]
            rw [Finset.sum_add_distrib]
            refine add_le_add ?_ ?_
            · rw [Finset.sum_const, nsmul_eq_mul]
              calc ((BadQ j).card : ℝ) * ((4 * (h : ℝ)) ^ d * (2 * r') ^ (d * h) * P_n⁻¹)
                  ≤ ((3 : ℝ) ^ h / (K : ℝ) * P_n) *
                      ((4 * (h : ℝ)) ^ d * (2 * r') ^ (d * h) * P_n⁻¹) :=
                    mul_le_mul_of_nonneg_right (hBadQ_card j) (by positivity)
                _ = ((3 : ℝ) ^ h / (K : ℝ)) * (4 * (h : ℝ)) ^ d * (2 * r') ^ (d * h) := by
                    field_simp [hPn_pos.ne']
            · have hsub_sum : ∑ q ∈ BadQ j,
                  (20 : ℝ) ^ d * (2 * r') ^ (d * (h - 1)) * (intVecNorm q ^ d)⁻¹ * P_n⁻¹ ≤
                  ∑ q ∈ AllQ,
                    (20 : ℝ) ^ d * (2 * r') ^ (d * (h - 1)) * (intVecNorm q ^ d)⁻¹ * P_n⁻¹ :=
                Finset.sum_le_sum_of_subset_of_nonneg (hBadQ_sub j) fun q _ _ ↦ by
                  have := intVecNorm_nonneg q; positivity
              refine hsub_sum.trans ?_
              have hfac : (∑ q ∈ AllQ,
                  (20 : ℝ) ^ d * (2 * r') ^ (d * (h - 1)) * (intVecNorm q ^ d)⁻¹ * P_n⁻¹) =
                  ((20 : ℝ) ^ d * (2 * r') ^ (d * (h - 1))) *
                    ((∑ q ∈ AllQ, (intVecNorm q ^ d)⁻¹) * P_n⁻¹) := by
                simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
              rw [hfac]
              have hsq := sum_inv_intVecNorm_pow_le hd hh Q hQ_ge1
              exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
          calc (∑ j : Fin h, ∑ q ∈ BadQ j, _)
              ≤ ∑ _j : Fin h, (((3 : ℝ) ^ h / (K : ℝ)) * (4 * (h : ℝ)) ^ d * (2 * r') ^ (d * h) +
                  2 * (3 : ℝ) ^ h * (20 : ℝ) ^ d * (2 * r') ^ (d * (h - 1)) *
                    (Real.sqrt (Q_min_n n : ℝ))⁻¹) :=
                Finset.sum_le_sum fun j _ ↦ hj_bound j
            _ = (h : ℝ) * ((3 : ℝ) ^ h / (K : ℝ)) * (4 * (h : ℝ)) ^ d * (2 * r') ^ (d * h) +
                  C_t2 * (Real.sqrt (Q_min_n n : ℝ))⁻¹ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                dsimp only [C_t2]; ring
            _ ≤ (1 / 4 : ℝ) * (2 * r') ^ (d * h) + (1 / 4 : ℝ) * (2 * r') ^ (d * h) := by
                refine add_le_add ?_ ht2_n
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [show (h : ℝ) * ((3 : ℝ) ^ h / (K : ℝ)) * (4 * (h : ℝ)) ^ d =
                    ((h : ℝ) * (3 : ℝ) ^ h * (4 * (h : ℝ)) ^ d) / (K : ℝ) by ring,
                  div_le_iff₀ hK_pos]
                have hle_max : (4 * (h : ℝ)) ^ d ≤ ((4 * max 1 h : ℕ) : ℝ) ^ d :=
                  pow_le_pow_left₀ (by positivity)
                    (by rw [Nat.cast_mul, Nat.cast_ofNat]
                        exact mul_le_mul_of_nonneg_left
                          (Nat.cast_le.mpr (le_max_right 1 h)) (by norm_num)) d
                have hK_bound : 4 * (h : ℝ) * (3 : ℝ) ^ h * ((4 * max 1 h : ℕ) : ℝ) ^ d ≤
                    (K : ℝ) := by
                  dsimp only [K]; rw [linearFormsCutoff_def]
                  have hnat : 4 * h * 3 ^ h * (4 * max 1 h) ^ d ≤
                      4 * h * 3 ^ h * (4 * max 1 h) ^ d + 2 := Nat.le_add_right _ 2
                  exact_mod_cast hnat
                nlinarith [show (0 : ℝ) ≤ (h : ℝ) * (3 : ℝ) ^ h by positivity]
            _ = (1 / 2 : ℝ) * (2 * r') ^ (d * h) := by ring
  have hI₂_pi_le : Measure.pi μ (Metric.ball y' r' ∩ emb ⁻¹' I₂_real) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (2 * r') ^ (d * h)) :=
    (measure_mono hI₂_sub_pre).trans <| by
      rw [show emb ⁻¹' I₂_real = {A : Fin d → UnitCube h | (fun i ↦ (A i).1) ∈ I₂_real} from rfl,
        measure_pi_unitCubeSubtypeMeasure_preimage hI₂_meas]
      exact (measure_mono Set.inter_subset_left).trans hI₂_vol_le
  have hStage_ge : ENNReal.ofReal ((1 / 2 : ℝ) * (2 * r') ^ (d * h)) ≤
      Measure.pi μ (Metric.ball y' r' ∩ StageSet) := by
    have htot : ENNReal.ofReal ((2 * r') ^ (d * h)) ≤
        Measure.pi μ (Metric.ball y' r' ∩ StageSet) +
          ENNReal.ofReal ((1 / 2 : ℝ) * (2 * r') ^ (d * h)) := by
      rw [← hB'_vol]
      exact (measure_mono hcov_B').trans
        ((measure_union_le _ _).trans (add_le_add_right hI₂_pi_le _))
    have hsplit : ENNReal.ofReal ((2 * r') ^ (d * h)) =
        ENNReal.ofReal ((1 / 2 : ℝ) * (2 * r') ^ (d * h)) +
          ENNReal.ofReal ((1 / 2 : ℝ) * (2 * r') ^ (d * h)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [hsplit] at htot
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp htot
  calc ENNReal.ofReal c_ub * Measure.pi μ (Metric.ball x r)
      ≤ ENNReal.ofReal c_ub *
          (ENNReal.ofReal ((16 : ℝ) ^ (d * h)) * Measure.pi μ (Metric.ball y' r')) :=
        mul_le_mul_of_nonneg_left hB_le_B' zero_le
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * (2 * r') ^ (d * h)) := by
        rw [hB'_vol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [c_ub]
        have h16_ne : (16 : ℝ) ^ (d * h) ≠ 0 := by positivity
        field_simp [h16_ne]
    _ ≤ Measure.pi μ (Metric.ball y' r' ∩ StageSet) := hStage_ge
    _ ≤ Measure.pi μ (Metric.ball x r ∩ StageSet) :=
        measure_mono (Set.inter_subset_inter_left _ hB'_sub)

end LinearFormsUbiquity

end Papers.arxiv_2303_17134
