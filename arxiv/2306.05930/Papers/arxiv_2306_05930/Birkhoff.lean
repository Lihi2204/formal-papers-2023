module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaa Ibrahim, Bruno Salvy, "Positivity
   certificates for linear recurrences", arXiv:2306.05930, https://arxiv.org/abs/2306.05930.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05930.Defs
public import TauCeti.Data.Matrix.BirkhoffContraction
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Birkhoff's Contraction Theorem and Convergent Positive Contractions

Formalizes Section 4 (`sec:Friedland`) of Alaa Ibrahim and Bruno Salvy, *"Positivity certificates
for linear recurrences"* (`arXiv:2306.05930`):

- Birkhoff's cross-ratio minimum `ψ(A)` and contraction ratio `L(A) = (1 - √ψ(A)) / (1 + √ψ(A))`,
  connecting directly to `TauCeti.Data.Matrix.BirkhoffContraction` (`Matrix.projectiveDiameter`
  and `Matrix.hilbertProjectiveDist_mulVec_le`).
- **Birkhoff's Theorem (`main.tex:424-429`)**: exact supremum formula
  `L(A) = (1 - √ψ(A)) / (1 + √ψ(A))`, strict contractivity `L(A) < 1`, and continuity of `L` on
  positive matrices.
- **Theorem `thm:key` (`main.tex:435-448`)**: if `A(n) → A > 0` and `v > 0` is a Perron
  eigenvector of `A` (`A v = λ v`), then for every `r > 1` and sufficiently large `n`,
  `A(n)(B_r(v)) ⊆ B_r(v)`.

## Main definitions

- `Papers.arxiv_2306_05930.birkhoffPsi`
- `Papers.arxiv_2306_05930.birkhoffRatio`
- `Papers.arxiv_2306_05930.birkhoffContractionConst`

## Main results

- `Papers.arxiv_2306_05930.tanh_projectiveDiameter_div_four_eq_birkhoffRatio`
- `Papers.arxiv_2306_05930.birkhoff_contraction_theorem`
- `Papers.arxiv_2306_05930.continuousOn_birkhoffRatio`
- `Papers.arxiv_2306_05930.continuousOn_birkhoffContractionConst`
- `Papers.arxiv_2306_05930.eventually_mapsTo_coneB`
-/

public section

namespace Papers.arxiv_2306_05930

open scoped BigOperators
open Filter Matrix Topology

/-! ### 1. Birkhoff's Cross-Ratio Minimum `ψ(A)` and Ratio `L(A)` (`main.tex:424-429`) -/

/-- The cross-ratio minimum `ψ(A) = min_{i,j,k,l} (a_{ik} a_{jl}) / (a_{il} a_{jk})` appearing in
Birkhoff's theorem (`main.tex:427`). -/
noncomputable def birkhoffPsi {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : Fin d × Fin d × Fin d × Fin d ↦
    A p.1 p.2.2.1 * A p.2.1 p.2.2.2 / (A p.1 p.2.2.2 * A p.2.1 p.2.2.1)

/-- The explicit Birkhoff contraction factor `(1 - √ψ(A)) / (1 + √ψ(A))` (`main.tex:427`). -/
noncomputable def birkhoffRatio {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 - Real.sqrt (birkhoffPsi A)) / (1 + Real.sqrt (birkhoffPsi A))

/-- Birkhoff's contraction constant `L(A) = sup_{x ≠ α y} d_H(Ax, Ay) / d_H(x, y)` on `ℝ_{>0}^d`
(`main.tex:426`). -/
noncomputable def birkhoffContractionConst {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup {q : ℝ | ∃ x y : Fin d → ℝ,
    VecPos x ∧ VecPos y ∧ (¬ ∃ α : ℝ, x = α • y) ∧
    q = hilbertDist (A *ᵥ x) (A *ᵥ y) / hilbertDist x y}

theorem birkhoffPsi_le {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ) (i j k l : Fin d) :
    birkhoffPsi A ≤ A i k * A j l / (A i l * A j k) :=
  Finset.inf'_le (f := fun p : Fin d × Fin d × Fin d × Fin d ↦
    A p.1 p.2.2.1 * A p.2.1 p.2.2.2 / (A p.1 p.2.2.2 * A p.2.1 p.2.2.1))
    (Finset.mem_univ (i, j, k, l))

theorem exists_eq_birkhoffPsi {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ) :
    ∃ i j k l : Fin d, birkhoffPsi A = A i k * A j l / (A i l * A j k) := by
  obtain ⟨⟨i, j, k, l⟩, _, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun p : Fin d × Fin d × Fin d × Fin d ↦
      A p.1 p.2.2.1 * A p.2.1 p.2.2.2 / (A p.1 p.2.2.2 * A p.2.1 p.2.2.1))
  exact ⟨i, j, k, l, h⟩

theorem birkhoffPsi_pos {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ} (hA : MatPos A) :
    0 < birkhoffPsi A := by
  rw [birkhoffPsi, Finset.lt_inf'_iff]
  rintro ⟨i, j, k, l⟩ _
  exact div_pos (mul_pos (hA.apply i k) (hA.apply j l)) (mul_pos (hA.apply i l) (hA.apply j k))

theorem birkhoffPsi_le_one {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ} (hA : MatPos A) :
    birkhoffPsi A ≤ 1 := by
  let i₀ : Fin d := 0
  have h := birkhoffPsi_le A i₀ i₀ i₀ i₀
  have hne : A i₀ i₀ * A i₀ i₀ ≠ 0 :=
    mul_ne_zero (ne_of_gt (hA.apply i₀ i₀)) (ne_of_gt (hA.apply i₀ i₀))
  rwa [div_self hne] at h

theorem birkhoffRatio_nonneg {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ} (hA : MatPos A) :
    0 ≤ birkhoffRatio A := by
  rw [birkhoffRatio]
  have h1 : Real.sqrt (birkhoffPsi A) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (birkhoffPsi_le_one hA)
  exact div_nonneg (sub_nonneg.mpr h1) (by positivity)

theorem birkhoffRatio_lt_one {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ} (hA : MatPos A) :
    birkhoffRatio A < 1 := by
  rw [birkhoffRatio, div_lt_one (by positivity)]
  have hs : 0 < Real.sqrt (birkhoffPsi A) := Real.sqrt_pos.mpr (birkhoffPsi_pos hA)
  linarith

/-- For a positive matrix `A`, `TauCeti`'s projective diameter equals `-log ψ(A)`. -/
theorem projectiveDiameter_eq_neg_log_birkhoffPsi {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : MatPos A) :
    A.projectiveDiameter = -Real.log (birkhoffPsi A) := by
  have hpsi_pos : 0 < birkhoffPsi A := birkhoffPsi_pos hA
  have hpsi_le : birkhoffPsi A ≤ 1 := birkhoffPsi_le_one hA
  have hneg_nn : 0 ≤ -Real.log (birkhoffPsi A) :=
    neg_nonneg.mpr (Real.log_nonpos (le_of_lt hpsi_pos) hpsi_le)
  apply le_antisymm
  · refine Matrix.projectiveDiameter_le (fun i j k l ↦ ?_) hneg_nn
    rw [← Real.log_inv]
    have hpos : 0 < A i k * A j l / (A i l * A j k) :=
      div_pos (mul_pos (hA.apply i k) (hA.apply j l)) (mul_pos (hA.apply i l) (hA.apply j k))
    refine Real.log_le_log hpos ?_
    rw [le_inv_comm₀ hpos hpsi_pos, inv_div]
    exact birkhoffPsi_le A i j l k
  · obtain ⟨i, j, k, l, hEq⟩ := exists_eq_birkhoffPsi A
    rw [hEq, ← Real.log_inv, inv_div]
    have hlog := Matrix.log_le_projectiveDiameter A i j l k
    simpa only [mul_comm (A j k)] using hlog

/-- Bridge to `TauCeti.Data.Matrix.BirkhoffContraction`: `tanh (A.projectiveDiameter / 4)` equals
Birkhoff's contraction factor `(1 - √ψ(A)) / (1 + √ψ(A))`. -/
theorem tanh_projectiveDiameter_div_four_eq_birkhoffRatio {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : MatPos A) :
    Real.tanh (A.projectiveDiameter / 4) = birkhoffRatio A := by
  have hpsi_pos : 0 < birkhoffPsi A := birkhoffPsi_pos hA
  set s := Real.sqrt (birkhoffPsi A) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpsi_pos
  set t := Real.sqrt s with ht_def
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hs_pos
  have ht2 : t ^ 2 = s := Real.sq_sqrt (le_of_lt hs_pos)
  have ht4 : t ^ 4 = birkhoffPsi A := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [ht2]
      _ = birkhoffPsi A := Real.sq_sqrt (le_of_lt hpsi_pos)
  have harg : A.projectiveDiameter / 4 = -Real.log t := by
    rw [projectiveDiameter_eq_neg_log_birkhoffPsi hA, ← ht4, Real.log_pow]
    ring
  rw [harg, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, neg_neg,
    Real.exp_neg, Real.exp_log ht_pos]
  rw [birkhoffRatio, ← hs_def, ← ht2]
  have hne1 : t ≠ 0 := ne_of_gt ht_pos
  have hne2 : t⁻¹ + t ≠ 0 := ne_of_gt (add_pos (inv_pos.mpr ht_pos) ht_pos)
  have hne3 : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3]

/-- Birkhoff's contraction inequality (`main.tex:428`), obtained directly from
`TauCeti.Data.Matrix.BirkhoffContraction`. -/
theorem hilbertDist_mulVec_le_birkhoffRatio {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : MatPos A) {x y : Fin d → ℝ}
    (hx : VecPos x) (hy : VecPos y) :
    hilbertDist (A *ᵥ x) (A *ᵥ y) ≤ birkhoffRatio A * hilbertDist x y := by
  rw [← tanh_projectiveDiameter_div_four_eq_birkhoffRatio hA]
  exact Matrix.hilbertProjectiveDist_mulVec_le hA.apply hx.apply hy.apply

/-! ### 2. Exact Equality in Birkhoff's Theorem (`main.tex:424-429`) -/

/-- Auxiliary directional-derivative computation witnessing sharpness of Birkhoff's constant. -/
private theorem birkhoff_sharpness_deriv {a1 a2 b1 b2 : ℝ}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (hb1 : 0 < b1) (hb2 : 0 < b2) :
    let α := Real.sqrt (b2 * a2)
    let β := Real.sqrt (b1 * a1)
    let f : ℝ → ℝ := fun δ ↦
      Real.log (b1 * α * Real.exp δ + b2 * β) - Real.log (a1 * α * Real.exp δ + a2 * β)
    HasDerivAt f
      ((1 - Real.sqrt (a1 * b2 / (a2 * b1))) / (1 + Real.sqrt (a1 * b2 / (a2 * b1)))) 0 := by
  intro α β f
  have hα : 0 < α := Real.sqrt_pos.mpr (mul_pos hb2 ha2)
  have hβ : 0 < β := Real.sqrt_pos.mpr (mul_pos hb1 ha1)
  have hnum1 : 0 < b1 * α * Real.exp 0 + b2 * β := by positivity
  have hnum2 : 0 < a1 * α * Real.exp 0 + a2 * β := by positivity
  have hd1 : HasDerivAt (fun δ ↦ Real.log (b1 * α * Real.exp δ + b2 * β))
      ((b1 * α * Real.exp 0) / (b1 * α * Real.exp 0 + b2 * β)) 0 := by
    have hinner : HasDerivAt (fun δ ↦ b1 * α * Real.exp δ + b2 * β) (b1 * α * Real.exp 0) 0 := by
      simpa using ((Real.hasDerivAt_exp 0).const_mul (b1 * α)).add_const (b2 * β)
    exact hinner.log (ne_of_gt hnum1)
  have hd2 : HasDerivAt (fun δ ↦ Real.log (a1 * α * Real.exp δ + a2 * β))
      ((a1 * α * Real.exp 0) / (a1 * α * Real.exp 0 + a2 * β)) 0 := by
    have hinner : HasDerivAt (fun δ ↦ a1 * α * Real.exp δ + a2 * β) (a1 * α * Real.exp 0) 0 := by
      simpa using ((Real.hasDerivAt_exp 0).const_mul (a1 * α)).add_const (a2 * β)
    exact hinner.log (ne_of_gt hnum2)
  have hsub := hd1.sub hd2
  convert hsub using 1
  simp only [Real.exp_zero, mul_one]
  set p := Real.sqrt (a1 * b2 / (a2 * b1))
  have hp_sq : p ^ 2 = a1 * b2 / (a2 * b1) := Real.sq_sqrt (by positivity)
  have hp_pos : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have hrat1 : b2 * β = p * (b1 * α) := by
    have hsq : (b2 * β) ^ 2 = (p * (b1 * α)) ^ 2 := by
      calc (b2 * β) ^ 2 = b2 ^ 2 * β ^ 2 := by ring
        _ = b2 ^ 2 * (b1 * a1) := by rw [Real.sq_sqrt (by positivity)]
        _ = (a1 * b2 / (a2 * b1)) * (b1 ^ 2 * (b2 * a2)) := by
            field_simp [ne_of_gt ha1, ne_of_gt ha2, ne_of_gt hb1, ne_of_gt hb2]
        _ = p ^ 2 * (b1 ^ 2 * α ^ 2) := by rw [hp_sq, Real.sq_sqrt (by positivity)]
        _ = (p * (b1 * α)) ^ 2 := by ring
    nlinarith [sq_nonneg (b2 * β - p * (b1 * α)), mul_pos hb2 hβ, mul_pos hp_pos (mul_pos hb1 hα)]
  have hrat2 : p * (a2 * β) = a1 * α := by
    have hsq : (p * (a2 * β)) ^ 2 = (a1 * α) ^ 2 := by
      calc (p * (a2 * β)) ^ 2 = p ^ 2 * (a2 ^ 2 * β ^ 2) := by ring
        _ = (a1 * b2 / (a2 * b1)) * (a2 ^ 2 * (b1 * a1)) := by
            rw [hp_sq, Real.sq_sqrt (by positivity)]
        _ = a1 ^ 2 * (b2 * a2) := by
            field_simp [ne_of_gt ha1, ne_of_gt ha2, ne_of_gt hb1, ne_of_gt hb2]
        _ = a1 ^ 2 * α ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = (a1 * α) ^ 2 := by ring
    nlinarith [sq_nonneg (p * (a2 * β) - a1 * α), mul_pos hp_pos (mul_pos ha2 hβ),
      mul_pos ha1 hα]
  have hne1 : b1 * α + b2 * β ≠ 0 := by positivity
  have hne2 : a1 * α + a2 * β ≠ 0 := by positivity
  have hne3 : 1 + p ≠ 0 := by positivity
  have hne4 : b1 * α ≠ 0 := by positivity
  have hne5 : a2 * β ≠ 0 := by positivity
  rw [hrat1, ← hrat2]
  field_simp [hne1, hne2, hne3, hne4, hne5]
  ring

/-- **Birkhoff's Contraction Theorem (`main.tex:424-429`)**: for a positive `d × d` matrix `A`
with `d ≥ 2`, the Hilbert-metric Lipschitz constant `L(A)` equals
`(1 - √ψ(A)) / (1 + √ψ(A))`. -/
theorem birkhoff_contraction_theorem {d : ℕ} (hd : 2 ≤ d) [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : MatPos A) :
    birkhoffContractionConst A = birkhoffRatio A := by
  let S := {q : ℝ | ∃ x y : Fin d → ℝ,
    VecPos x ∧ VecPos y ∧ (¬ ∃ α : ℝ, x = α • y) ∧
    q = hilbertDist (A *ᵥ x) (A *ᵥ y) / hilbertDist x y}
  have hS_bdd : BddAbove S := by
    refine ⟨birkhoffRatio A, ?_⟩
    rintro q ⟨x, y, hx, hy, hnot, rfl⟩
    have hd_pos : 0 < hilbertDist x y := by
      have hnn := TauCeti.hilbertProjectiveDist_nonneg x y
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · exfalso
        obtain ⟨c, _, hEq⟩ :=
          (TauCeti.hilbertProjectiveDist_eq_zero_iff hx.apply hy.apply).mp h0.symm
        exact hnot ⟨c, hEq⟩
      · exact hpos
    rw [div_le_iff₀ hd_pos]
    exact hilbertDist_mulVec_le_birkhoffRatio hA hx hy
  have hS_nonempty : S.Nonempty := by
    let x : Fin d → ℝ := fun m ↦ if m.1 = 0 then 2 else 1
    let y : Fin d → ℝ := fun _ ↦ 1
    have hx : VecPos x := vecPos_iff.mpr fun m ↦ by dsimp only [x]; split_ifs <;> norm_num
    have hy : VecPos y := vecPos_iff.mpr fun _ ↦ zero_lt_one
    have hnot : ¬ ∃ α : ℝ, x = α • y := by
      rintro ⟨α, hEq⟩
      have h0 := congrFun hEq ⟨0, by omega⟩
      have h1 := congrFun hEq ⟨1, hd⟩
      simp [x, y] at h0 h1
      linarith
    exact ⟨hilbertDist (A *ᵥ x) (A *ᵥ y) / hilbertDist x y, x, y, hx, hy, hnot, rfl⟩
  apply le_antisymm
  · exact csSup_le hS_nonempty (by
      rintro q ⟨x, y, hx, hy, hnot, rfl⟩
      have hd_pos : 0 < hilbertDist x y := by
        rcases eq_or_lt_of_le (TauCeti.hilbertProjectiveDist_nonneg x y) with h0 | hpos
        · exfalso
          obtain ⟨c, _, hEq⟩ :=
            (TauCeti.hilbertProjectiveDist_eq_zero_iff hx.apply hy.apply).mp h0.symm
          exact hnot ⟨c, hEq⟩
        · exact hpos
      rw [div_le_iff₀ hd_pos]
      exact hilbertDist_mulVec_le_birkhoffRatio hA hx hy)
  · rcases eq_or_lt_of_le (birkhoffPsi_le_one hA) with hpsi1 | hpsi_lt
    · have hrat0 : birkhoffRatio A = 0 := by simp [birkhoffRatio, hpsi1]
      rw [hrat0]
      obtain ⟨q, x, y, hx, hy, hnot, rfl⟩ := hS_nonempty
      have hq_nn : 0 ≤ hilbertDist (A *ᵥ x) (A *ᵥ y) / hilbertDist x y :=
        div_nonneg (TauCeti.hilbertProjectiveDist_nonneg _ _)
          (TauCeti.hilbertProjectiveDist_nonneg _ _)
      exact hq_nn.trans (le_csSup hS_bdd ⟨x, y, hx, hy, hnot, rfl⟩)
    · obtain ⟨i, j, k, l, hEq⟩ := exists_eq_birkhoffPsi A
      have hkl : k ≠ l := by
        intro h
        subst h
        have h1 : A i k * A j k / (A i k * A j k) = 1 :=
          div_self (mul_ne_zero (ne_of_gt (hA.apply i k)) (ne_of_gt (hA.apply j k)))
        linarith
      let α : ℝ := Real.sqrt (A j l * A i l)
      let β : ℝ := Real.sqrt (A j k * A i k)
      have hα : 0 < α := Real.sqrt_pos.mpr (mul_pos (hA.apply j l) (hA.apply i l))
      have hβ : 0 < β := Real.sqrt_pos.mpr (mul_pos (hA.apply j k) (hA.apply i k))
      let f : ℝ → ℝ := fun δ ↦
        Real.log (A j k * α * Real.exp δ + A j l * β) -
        Real.log (A i k * α * Real.exp δ + A i l * β)
      have hderiv : HasDerivAt f (birkhoffRatio A) 0 := by
        rw [birkhoffRatio, hEq]
        exact birkhoff_sharpness_deriv (hA.apply i k) (hA.apply i l) (hA.apply j k) (hA.apply j l)
      have hslope : Tendsto (fun δ ↦ (f δ - f 0) / δ) (𝓝[>] 0) (𝓝 (birkhoffRatio A)) := by
        have h := hderiv.tendsto_slope_zero_right
        simpa [smul_eq_mul, div_eq_inv_mul] using h
      refine le_of_forall_lt fun η hη ↦ ?_
      have hmem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), η < (f δ - f 0) / δ :=
        hslope.eventually (lt_mem_nhds hη)
      have hmem' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ η < (f δ - f 0) / δ :=
        eventually_nhdsWithin_iff.mpr (by
          filter_upwards [eventually_nhdsWithin_iff.mp hmem] with δ hδ hpos
          exact ⟨hpos, hδ hpos⟩)
      obtain ⟨δ, hδ_pos, hδ_gt⟩ := hmem'.exists
      let u : ℝ → Fin d → ℝ := fun ε m ↦
        (if m = k then α else 0) + (if m = l then β else 0) + ε
      let v : ℝ → Fin d → ℝ := fun ε m ↦
        (if m = k then α * Real.exp δ else 0) + (if m = l then β else 0) + ε
      have hAu_tend : ∀ r : Fin d,
          Tendsto (fun ε ↦ (A *ᵥ u ε) r) (𝓝[>] 0) (𝓝 (A r k * α + A r l * β)) := by
        intro r
        have hform : ∀ ε : ℝ, (A *ᵥ u ε) r =
            (A r k * α + A r l * β) + ε * ∑ m : Fin d, A r m := by
          intro ε
          rw [Matrix.mulVec, dotProduct]
          have hterm : ∀ m : Fin d, A r m * u ε m =
              (if m = k then A r m * α else 0) +
              (if m = l then A r m * β else 0) + ε * A r m := by
            intro m
            simp only [u]
            split_ifs <;> ring
          simp_rw [hterm, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
        simp_rw [hform]
        have h0 : Tendsto (fun ε : ℝ ↦ (A r k * α + A r l * β) + ε * ∑ m : Fin d, A r m)
            (𝓝[>] 0) (𝓝 ((A r k * α + A r l * β) + 0 * ∑ m : Fin d, A r m)) :=
          tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _)
        simpa using h0
      have hAv_tend : ∀ r : Fin d,
          Tendsto (fun ε ↦ (A *ᵥ v ε) r) (𝓝[>] 0)
            (𝓝 (A r k * α * Real.exp δ + A r l * β)) := by
        intro r
        have hform : ∀ ε : ℝ, (A *ᵥ v ε) r =
            (A r k * α * Real.exp δ + A r l * β) + ε * ∑ m : Fin d, A r m := by
          intro ε
          rw [Matrix.mulVec, dotProduct]
          have hterm : ∀ m : Fin d, A r m * v ε m =
              (if m = k then A r m * (α * Real.exp δ) else 0) +
              (if m = l then A r m * β else 0) + ε * A r m := by
            intro m
            simp only [v]
            split_ifs <;> ring
          simp_rw [hterm, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
          ring
        simp_rw [hform]
        have h0 : Tendsto
            (fun ε : ℝ ↦ (A r k * α * Real.exp δ + A r l * β) + ε * ∑ m : Fin d, A r m)
            (𝓝[>] 0) (𝓝 ((A r k * α * Real.exp δ + A r l * β) + 0 * ∑ m : Fin d, A r m)) :=
          tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _)
        simpa using h0
      have hcross_tend : Tendsto
          (fun ε ↦ Real.log ((A *ᵥ v ε) j * (A *ᵥ u ε) i /
            ((A *ᵥ u ε) j * (A *ᵥ v ε) i)) / δ)
          (𝓝[>] 0) (𝓝 ((f δ - f 0) / δ)) := by
        have hAjk := hA.apply j k; have hAjl := hA.apply j l
        have hAik := hA.apply i k; have hAil := hA.apply i l
        have hp1 : 0 < A j k * α * Real.exp δ + A j l * β := by positivity
        have hp2 : 0 < A i k * α + A i l * β := by positivity
        have hp3 : 0 < A j k * α + A j l * β := by positivity
        have hp4 : 0 < A i k * α * Real.exp δ + A i l * β := by positivity
        have hlim_val : Real.log ((A j k * α * Real.exp δ + A j l * β) *
              (A i k * α + A i l * β) /
              ((A j k * α + A j l * β) * (A i k * α * Real.exp δ + A i l * β))) =
            f δ - f 0 := by
          rw [Real.log_div (ne_of_gt (mul_pos hp1 hp2)) (ne_of_gt (mul_pos hp3 hp4)),
            Real.log_mul (ne_of_gt hp1) (ne_of_gt hp2),
            Real.log_mul (ne_of_gt hp3) (ne_of_gt hp4)]
          simp only [f, Real.exp_zero, mul_one]
          ring
        rw [← hlim_val]
        have hnum_tend := (hAv_tend j).mul (hAu_tend i)
        have hden_tend := (hAu_tend j).mul (hAv_tend i)
        have hden_ne : (A j k * α + A j l * β) * (A i k * α * Real.exp δ + A i l * β) ≠ 0 := by
          positivity
        have hdiv_tend := hnum_tend.div hden_tend hden_ne
        have hdiv_ne : (A j k * α * Real.exp δ + A j l * β) * (A i k * α + A i l * β) /
            ((A j k * α + A j l * β) * (A i k * α * Real.exp δ + A i l * β)) ≠ 0 := by
          positivity
        exact (hdiv_tend.log hdiv_ne).div_const δ
      have hε_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < ε ∧ η < Real.log ((A *ᵥ v ε) j * (A *ᵥ u ε) i /
            ((A *ᵥ u ε) j * (A *ᵥ v ε) i)) / δ :=
        eventually_nhdsWithin_iff.mpr (by
          filter_upwards [eventually_nhdsWithin_iff.mp (hcross_tend.eventually (lt_mem_nhds hδ_gt))]
            with ε hε hpos
          exact ⟨hpos, hε hpos⟩)
      obtain ⟨ε, hε_pos, hε_gt⟩ := hε_ev.exists
      have hu_pos : VecPos (u ε) := vecPos_iff.mpr fun m ↦ by
        simp only [u]
        have h1 : (0 : ℝ) ≤ if m = k then α else 0 := by split_ifs <;> linarith
        have h2 : (0 : ℝ) ≤ if m = l then β else 0 := by split_ifs <;> linarith
        linarith
      have hv_pos : VecPos (v ε) := vecPos_iff.mpr fun m ↦ by
        simp only [v]
        have h1 : (0 : ℝ) ≤ if m = k then α * Real.exp δ else 0 := by
          split_ifs <;> positivity
        have h2 : (0 : ℝ) ≤ if m = l then β else 0 := by split_ifs <;> linarith
        linarith
      have hnot_prop : ¬ ∃ c : ℝ, v ε = c • u ε := by
        rintro ⟨c, hEq⟩
        have hk_eq := congrFun hEq k
        have hl_eq := congrFun hEq l
        simp only [v, u, Pi.smul_apply, smul_eq_mul, ↓reduceIte, hkl, hkl.symm, add_zero,
          zero_add] at hk_eq hl_eq
        have hc1 : c = 1 := by
          have hβe : β + ε ≠ 0 := by positivity
          nlinarith
        subst hc1
        have hexp : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδ_pos
        nlinarith
      have hd_pos : 0 < hilbertDist (v ε) (u ε) := by
        rcases eq_or_lt_of_le (TauCeti.hilbertProjectiveDist_nonneg (v ε) (u ε)) with h0 | hpos
        · exfalso
          obtain ⟨c, _, hEq⟩ :=
            (TauCeti.hilbertProjectiveDist_eq_zero_iff hv_pos.apply hu_pos.apply).mp h0.symm
          exact hnot_prop ⟨c, hEq⟩
        · exact hpos
      have hd_le : hilbertDist (v ε) (u ε) ≤ δ := by
        refine TauCeti.hilbertProjectiveDist_le (fun m n ↦ ?_) (le_of_lt hδ_pos)
        rw [← Real.log_exp δ]
        refine Real.log_le_log
          (div_pos (mul_pos (hv_pos.apply m) (hu_pos.apply n))
            (mul_pos (hu_pos.apply m) (hv_pos.apply n))) ?_
        rw [div_le_iff₀ (mul_pos (hu_pos.apply m) (hv_pos.apply n))]
        have h1 : v ε m ≤ Real.exp δ * u ε m := by
          simp only [v, u]
          have hexp1 : 1 ≤ Real.exp δ := le_of_lt (Real.one_lt_exp_iff.mpr hδ_pos)
          have hβ_nn : (0 : ℝ) ≤ if m = l then β else 0 := by split_ifs <;> linarith
          split_ifs <;> nlinarith
        have h2 : u ε n ≤ v ε n := by
          simp only [v, u]
          have hexp1 : 1 ≤ Real.exp δ := le_of_lt (Real.one_lt_exp_iff.mpr hδ_pos)
          split_ifs <;> nlinarith
        calc v ε m * u ε n ≤ (Real.exp δ * u ε m) * v ε n :=
              mul_le_mul h1 h2 (le_of_lt (hu_pos.apply n)) (by positivity)
          _ = Real.exp δ * (u ε m * v ε n) := by ring
      have hlog_le : Real.log ((A *ᵥ v ε) j * (A *ᵥ u ε) i /
            ((A *ᵥ u ε) j * (A *ᵥ v ε) i)) ≤
          hilbertDist (A *ᵥ v ε) (A *ᵥ u ε) :=
        TauCeti.log_le_hilbertProjectiveDist (A *ᵥ v ε) (A *ᵥ u ε) j i
      have hquot_ge : Real.log ((A *ᵥ v ε) j * (A *ᵥ u ε) i /
            ((A *ᵥ u ε) j * (A *ᵥ v ε) i)) / δ ≤
          hilbertDist (A *ᵥ v ε) (A *ᵥ u ε) / hilbertDist (v ε) (u ε) := by
        calc Real.log ((A *ᵥ v ε) j * (A *ᵥ u ε) i / ((A *ᵥ u ε) j * (A *ᵥ v ε) i)) / δ
            ≤ hilbertDist (A *ᵥ v ε) (A *ᵥ u ε) / δ :=
              div_le_div_of_nonneg_right hlog_le (le_of_lt hδ_pos)
          _ ≤ hilbertDist (A *ᵥ v ε) (A *ᵥ u ε) / hilbertDist (v ε) (u ε) :=
              div_le_div_of_nonneg_left (TauCeti.hilbertProjectiveDist_nonneg _ _) hd_pos hd_le
      exact lt_of_lt_of_le (lt_of_lt_of_le hε_gt hquot_ge)
        (le_csSup hS_bdd ⟨v ε, u ε, hv_pos, hu_pos, hnot_prop, rfl⟩)

/-! ### 3. Continuity of `birkhoffRatio`, `birkhoffContractionConst`, and `hilbertDist` -/

private theorem continuousOn_finset_inf' {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {t : Set X} {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ s.inf' hs fun i ↦ f i x) t := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [Finset.inf'_singleton] using hf i (Finset.mem_singleton_self i)
  | cons a s' ha hs' ih =>
    have hEq : (fun x ↦ (s'.cons a ha).inf' ⟨a, Finset.mem_cons_self a s'⟩ fun i ↦ f i x) =
        fun x ↦ min (f a x) (s'.inf' hs' fun i ↦ f i x) := by
      ext x
      apply le_antisymm
      · exact le_min (Finset.inf'_le _ (Finset.mem_cons_self a s'))
          (Finset.le_inf' hs' _ fun i hi ↦ Finset.inf'_le _ (Finset.mem_cons_of_mem hi))
      · refine Finset.le_inf' _ _ fun i hi ↦ ?_
        rcases Finset.mem_cons.mp hi with rfl | hi'
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (Finset.inf'_le _ hi')
    rw [hEq]
    exact ContinuousOn.inf (hf a (Finset.mem_cons_self a s'))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem continuous_finset_sup' {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [Finset.sup'_singleton] using hf i (Finset.mem_singleton_self i)
  | cons a s' ha hs' ih =>
    have hEq : (fun x ↦ (s'.cons a ha).sup' ⟨a, Finset.mem_cons_self a s'⟩ fun i ↦ f i x) =
        fun x ↦ max (f a x) (s'.sup' hs' fun i ↦ f i x) := by
      ext x
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i hi ↦ ?_
        rcases Finset.mem_cons.mp hi with rfl | hi'
        · exact le_max_left _ _
        · exact (Finset.le_sup' (fun j ↦ f j x) hi').trans (le_max_right _ _)
      · exact max_le (Finset.le_sup' (fun j ↦ f j x) (Finset.mem_cons_self a s'))
          (Finset.sup'_le hs' _ fun i hi ↦
            Finset.le_sup' (fun j ↦ f j x) (Finset.mem_cons_of_mem hi))
    rw [hEq]
    exact Continuous.max (hf a (Finset.mem_cons_self a s'))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem continuous_finset_inf' {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs fun i ↦ f i x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [Finset.inf'_singleton] using hf i (Finset.mem_singleton_self i)
  | cons a s' ha hs' ih =>
    have hEq : (fun x ↦ (s'.cons a ha).inf' ⟨a, Finset.mem_cons_self a s'⟩ fun i ↦ f i x) =
        fun x ↦ min (f a x) (s'.inf' hs' fun i ↦ f i x) := by
      ext x
      apply le_antisymm
      · exact le_min (Finset.inf'_le _ (Finset.mem_cons_self a s'))
          (Finset.le_inf' hs' _ fun i hi ↦ Finset.inf'_le _ (Finset.mem_cons_of_mem hi))
      · refine Finset.le_inf' _ _ fun i hi ↦ ?_
        rcases Finset.mem_cons.mp hi with rfl | hi'
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (Finset.inf'_le _ hi')
    rw [hEq]
    exact Continuous.min (hf a (Finset.mem_cons_self a s'))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Continuity of `ψ(A)` on the open set of positive matrices. -/
theorem continuousOn_birkhoffPsi {d : ℕ} [NeZero d] :
    ContinuousOn (birkhoffPsi (d := d)) {A | MatPos A} := by
  refine continuousOn_finset_inf' Finset.univ_nonempty fun p _ ↦ ?_
  have h1 : ContinuousOn (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A p.1 p.2.2.1 * A p.2.1 p.2.2.2)
      {A | MatPos A} :=
    ((continuous_apply_apply p.1 p.2.2.1).continuousOn).mul
      ((continuous_apply_apply p.2.1 p.2.2.2).continuousOn)
  have h2 : ContinuousOn (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A p.1 p.2.2.2 * A p.2.1 p.2.2.1)
      {A | MatPos A} :=
    ((continuous_apply_apply p.1 p.2.2.2).continuousOn).mul
      ((continuous_apply_apply p.2.1 p.2.2.1).continuousOn)
  exact h1.div h2 fun A hA ↦
    mul_ne_zero (ne_of_gt (hA.apply p.1 p.2.2.2)) (ne_of_gt (hA.apply p.2.1 p.2.2.1))

/-- Continuity of `birkhoffRatio A = (1 - √ψ(A)) / (1 + √ψ(A))` on positive matrices
(`main.tex:428`). -/
theorem continuousOn_birkhoffRatio {d : ℕ} [NeZero d] :
    ContinuousOn (birkhoffRatio (d := d)) {A | MatPos A} := by
  have hsqrt : ContinuousOn (fun A : Matrix (Fin d) (Fin d) ℝ ↦ Real.sqrt (birkhoffPsi A))
      {A | MatPos A} :=
    Real.continuous_sqrt.comp_continuousOn continuousOn_birkhoffPsi
  exact (continuousOn_const.sub hsqrt).div (continuousOn_const.add hsqrt) fun A _ ↦ by positivity

/-- Continuity of Birkhoff's contraction constant `L(A)` on positive matrices (`main.tex:428`). -/
theorem continuousOn_birkhoffContractionConst {d : ℕ} (hd : 2 ≤ d) [NeZero d] :
    ContinuousOn (birkhoffContractionConst (d := d)) {A | MatPos A} :=
  continuousOn_birkhoffRatio.congr fun _ hA ↦ birkhoff_contraction_theorem hd hA

/-- Positive matrices form an open subset of `Matrix (Fin d) (Fin d) ℝ`. -/
theorem isOpen_matPos {d : ℕ} : IsOpen {A : Matrix (Fin d) (Fin d) ℝ | MatPos A} := by
  have hEq : {A : Matrix (Fin d) (Fin d) ℝ | MatPos A} =
      ⋂ i : Fin d, ⋂ j : Fin d, {A | 0 < A i j} := by
    ext A; simp [matPos_iff]
  rw [hEq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_lt continuous_const (continuous_apply_apply i j)

/-- Positive vectors form an open subset of `Fin d → ℝ`. -/
theorem isOpen_vecPos {d : ℕ} : IsOpen {v : Fin d → ℝ | VecPos v} := by
  have hEq : {v : Fin d → ℝ | VecPos v} = ⋂ i : Fin d, {v | 0 < v i} := by
    ext v; simp [vecPos_iff]
  rw [hEq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

/-- If `x_n → x₀ > 0` and `y_n → y₀ > 0`, then `d_H(x_n, y_n) → d_H(x₀, y₀)`. -/
theorem tendsto_hilbertDist {d : ℕ} [NeZero d] {x y : ℕ → Fin d → ℝ} {x₀ y₀ : Fin d → ℝ}
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hx₀ : VecPos x₀) (hy₀ : VecPos y₀) :
    Tendsto (fun n ↦ hilbertDist (x n) (y n)) atTop (𝓝 (hilbertDist x₀ y₀)) := by
  have hx_ev : ∀ᶠ n in atTop, VecPos (x n) :=
    hx.eventually (isOpen_vecPos.mem_nhds hx₀)
  have hy_ev : ∀ᶠ n in atTop, VecPos (y n) :=
    hy.eventually (isOpen_vecPos.mem_nhds hy₀)
  have hcongr : (fun n ↦ hilbertDist (x n) (y n)) =ᶠ[atTop]
      fun n ↦ Real.log ((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x n i / y n i)) /
        (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x n i / y n i))) := by
    filter_upwards [hx_ev, hy_ev] with n hxn hyn
    exact hilbertDist_eq_log_sup_div_inf hxn hyn
  rw [tendsto_congr' hcongr, hilbertDist_eq_log_sup_div_inf hx₀ hy₀]
  have hratio : ∀ i : Fin d, Tendsto (fun n ↦ x n i / y n i) atTop (𝓝 (x₀ i / y₀ i)) :=
    fun i ↦ ((continuous_apply i).tendsto x₀ |>.comp hx).div
      ((continuous_apply i).tendsto y₀ |>.comp hy) (ne_of_gt (hy₀.apply i))
  have hsup : Tendsto (fun n ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x n i / y n i))
      atTop (𝓝 (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x₀ i / y₀ i))) := by
    have hcont : Continuous (fun f : Fin d → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty f) :=
      continuous_finset_sup' Finset.univ_nonempty fun i _ ↦ continuous_apply i
    exact (hcont.tendsto (fun i ↦ x₀ i / y₀ i)).comp (tendsto_pi_nhds.mpr hratio)
  have hinf : Tendsto (fun n ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x n i / y n i))
      atTop (𝓝 (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x₀ i / y₀ i))) := by
    have hcont : Continuous (fun f : Fin d → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty f) :=
      continuous_finset_inf' Finset.univ_nonempty fun i _ ↦ continuous_apply i
    exact (hcont.tendsto (fun i ↦ x₀ i / y₀ i)).comp (tendsto_pi_nhds.mpr hratio)
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x₀ i / y₀ i) := by
    rw [Finset.lt_inf'_iff]
    exact fun i _ ↦ div_pos (hx₀.apply i) (hy₀.apply i)
  have hsup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x₀ i / y₀ i) :=
    lt_of_lt_of_le hinf_pos ((Finset.inf'_le (fun i ↦ x₀ i / y₀ i) (Finset.mem_univ 0)).trans
      (Finset.le_sup' (fun i ↦ x₀ i / y₀ i) (Finset.mem_univ 0)))
  exact (hsup.div hinf (ne_of_gt hinf_pos)).log (ne_of_gt (div_pos hsup_pos hinf_pos))

/-! ### 4. Key Theorem: Eventual Cone Contraction (`thm:key`, `main.tex:435-448`) -/

/-- **Perron's theorem** for positive matrices (`main.tex:430-432, 436`), imported directly from
`TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive`. -/
theorem exists_perron_eigenvector_of_matPos {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : MatPos A) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ v : Fin d → ℝ, VecPos v ∧ A *ᵥ v = lam • v := by
  obtain ⟨lam, hlam, v, hv, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_pos hA.apply
  exact ⟨lam, hlam, v, vecPos_iff.mpr hv, hAv⟩

/-- **Theorem `thm:key` (`main.tex:435-448`)**: if `A(n) → A > 0`, `v > 0` satisfies `A v = λ v`,
and `r > 1`, then for all sufficiently large `n`, `A(n)(B_r(v)) ⊆ B_r(v)`. (In fact `A(n) > 0`
for small `n` is not needed, as `A(n) → A > 0` already ensures `A(n) > 0` eventually.) -/
theorem eventually_mapsTo_coneB {d : ℕ} [NeZero d]
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {A_lim : Matrix (Fin d) (Fin d) ℝ}
    (hlim : IsPoincareType A A_lim) (hA : MatPos A_lim)
    {lam : ℝ} {v : Fin d → ℝ} (hv : VecPos v) (hAv : A_lim *ᵥ v = lam • v)
    {r : ℝ} (hr : 1 < r) :
    ∃ K : ℕ, ∀ n ≥ K, ∀ x ∈ coneB (r : WithTop ℝ) v, A n *ᵥ x ∈ coneB (r : WithTop ℝ) v := by
  have hlam_pos : 0 < lam := by
    have h0 : 0 < (A_lim *ᵥ v) 0 := (hA.mulVec_vecPos hv).apply 0
    rw [hAv, Pi.smul_apply, smul_eq_mul] at h0
    exact (mul_pos_iff_of_pos_right (hv.apply 0)).mp h0
  have hAn_pos : ∀ᶠ n in atTop, MatPos (A n) :=
    hlim.tendsto.eventually (isOpen_matPos.mem_nhds hA)
  have hL_tend : Tendsto (fun n ↦ birkhoffRatio (A n)) atTop (𝓝 (birkhoffRatio A_lim)) :=
    (continuousOn_birkhoffRatio.continuousAt (isOpen_matPos.mem_nhds hA)).tendsto.comp hlim.tendsto
  have hAv_tend : Tendsto (fun n ↦ A n *ᵥ v) atTop (𝓝 (A_lim *ᵥ v)) :=
    (Continuous.matrix_mulVec continuous_id continuous_const |>.tendsto A_lim).comp hlim.tendsto
  have hd_tend : Tendsto (fun n ↦ hilbertDist (A n *ᵥ v) v) atTop (𝓝 0) := by
    have h1 := tendsto_hilbertDist hAv_tend tendsto_const_nhds (hA.mulVec_vecPos hv) hv
    have hzero : hilbertDist (A_lim *ᵥ v) v = 0 := by
      rw [hAv]
      exact (TauCeti.hilbertProjectiveDist_smul_left (ne_of_gt hlam_pos) v v).trans
        (TauCeti.hilbertProjectiveDist_self v)
    rwa [hzero] at h1
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  have hsum_tend : Tendsto (fun n ↦ birkhoffRatio (A n) * Real.log r + hilbertDist (A n *ᵥ v) v)
      atTop (𝓝 (birkhoffRatio A_lim * Real.log r + 0)) :=
    (hL_tend.mul_const (Real.log r)).add hd_tend
  have hsum_lt : birkhoffRatio A_lim * Real.log r + 0 < Real.log r := by
    rw [add_zero]
    exact mul_lt_of_lt_one_left hlogr_pos (birkhoffRatio_lt_one hA)
  have hbound_ev : ∀ᶠ n in atTop,
      MatPos (A n) ∧ birkhoffRatio (A n) * Real.log r + hilbertDist (A n *ᵥ v) v < Real.log r :=
    hAn_pos.and (hsum_tend.eventually (gt_mem_nhds hsum_lt))
  rw [Filter.eventually_atTop] at hbound_ev
  obtain ⟨K, hK⟩ := hbound_ev
  refine ⟨K, fun n hn x hx ↦ ?_⟩
  obtain ⟨hAn, hlt⟩ := hK n hn
  obtain ⟨hx_pos, hx_dist⟩ := (mem_coneB_iff_hilbertDist_le (le_of_lt hr) hv).mp hx
  rw [mem_coneB_iff_hilbertDist_le (le_of_lt hr) hv]
  refine ⟨hAn.mulVec_vecPos hx_pos, ?_⟩
  have hAnv_ne : ∀ i, (A n *ᵥ v) i ≠ 0 := fun i ↦ ne_of_gt ((hAn.mulVec_vecPos hv).apply i)
  calc hilbertDist (A n *ᵥ x) v
      ≤ hilbertDist (A n *ᵥ x) (A n *ᵥ v) + hilbertDist (A n *ᵥ v) v :=
        TauCeti.hilbertProjectiveDist_triangle (A n *ᵥ x) v hAnv_ne
    _ ≤ birkhoffRatio (A n) * hilbertDist x v + hilbertDist (A n *ᵥ v) v :=
        add_le_add (hilbertDist_mulVec_le_birkhoffRatio hAn hx_pos hv) le_rfl
    _ ≤ birkhoffRatio (A n) * Real.log r + hilbertDist (A n *ᵥ v) v :=
        add_le_add (mul_le_mul_of_nonneg_left hx_dist (birkhoffRatio_nonneg hAn)) le_rfl
    _ ≤ Real.log r := le_of_lt hlt

/-- Infinite-radius companion to `eventually_mapsTo_coneB`: if `A(n) → A > 0`, then eventually
`A(n)(ℝ_{>0}^d) ⊆ ℝ_{>0}^d`. -/
theorem eventually_mapsTo_coneB_top {d : ℕ} [NeZero d]
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {A_lim : Matrix (Fin d) (Fin d) ℝ}
    (hlim : IsPoincareType A A_lim) (hA : MatPos A_lim) (v : Fin d → ℝ) :
    ∃ K : ℕ, ∀ n ≥ K, ∀ x ∈ coneB ⊤ v, A n *ᵥ x ∈ coneB ⊤ v := by
  have hAn_pos : ∀ᶠ n in atTop, MatPos (A n) :=
    hlim.tendsto.eventually (isOpen_matPos.mem_nhds hA)
  rw [Filter.eventually_atTop] at hAn_pos
  obtain ⟨K, hK⟩ := hAn_pos
  exact ⟨K, fun n hn x hx ↦ mem_coneB_top.mpr ((hK n hn).mulVec_vecPos (mem_coneB_top.mp hx))⟩

end Papers.arxiv_2306_05930
