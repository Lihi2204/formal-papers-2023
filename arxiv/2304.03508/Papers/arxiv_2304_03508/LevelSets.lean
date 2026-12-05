module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JuAe Song, "$\boldsymbol{T}$-algebra
   homomorphisms between rational function semifields of tropical curves", arXiv:2304.03508,
   https://arxiv.org/abs/2304.03508. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03508.FiberConstruction

/-!
# Admissible Chip-Firing Levels, Metric Spheres, and Finite-Point Fiber Level Sets

Formalization of Claims 3.12 and 3.13 and Lemma 3.20 of JuAe Song, *$\boldsymbol{T}$-algebra
homomorphisms between rational function
semifields of tropical curves* (`arXiv:2304.03508`):

1. **Level-set admissibility & monotonicity** (`IsValidCfPointLevel`,
   `IsValidCfRayComplementLevel`): Packages the regularity conditions of Claims 3.3 and 3.8 and
   proves downward monotonicity in the chip-firing parameter via equations `(\ref{eqn1})` and
   `(\ref{eqn2})`.
2. **Metric-graph geodesics & finite distance spheres** (`TropicalCurve.exists_mid_dist_eq`,
   `TropicalCurve.finite_sphere`): Existence of intermediate points along shortest paths and
   finiteness of every metric sphere $\{y \in \Gamma_1 \setminus \Gamma_{1\infty} \mid
   \mathrm{dist}(x, y) = d\}$ ($d > 0$).
3. **Sphere fiber characterizations (`cl6`, `lem7`, `cl5`)**:
   - `mem_maxPrimeFinite_sphere_subset`:
     $\bigcup_{\mathrm{dist}(x, y) = d} \mathrm{Max}'_y \subset
     \{ x' \in \Gamma_2 \mid \psi(\mathrm{CF}(\{x\}, \varepsilon))(x') = -d \}$.
   - `sphere_subset_maxPrimeFinite_general` and
     `sphere_subset_maxPrimeFinite`: Reverse inclusion for every admissible
     $\varepsilon > 0$ and $0 < d < \varepsilon$.

## Main declarations

- `IsValidCfPointLevel`, `IsValidCfRayComplementLevel`
- `TropicalCurve.exists_mid_dist_eq`, `TropicalCurve.finite_sphere`
- `mem_maxPrimeFinite_sphere_subset`, `sphere_subset_maxPrimeFinite_general`,
  `sphere_subset_maxPrimeFinite`

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - `\label{cl6}`: `mem_maxPrimeFinite_sphere_subset`.
  - `\label{cl5}`: `sphere_subset_maxPrimeFinite`.
  - `\label{lem7}`: `sphere_subset_maxPrimeFinite_general`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_03508

open MaxTropical MetricGraph Topology Filter

universe u v

/-! ### 1. Admissible Chip-Firing Levels & Monotonicity -/

section ValidLevels

variable {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}

/-- Admissibility condition from Claim 3.7 on
$f_l := \psi(\mathrm{CF}(\{p\}, l))$: $f_l$ takes values in $[-l, 0]$ and is locally affine
with nonzero integer slope at every point where $-l < f_l(x') < 0$. -/
def IsValidCfPointLevel (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂)
    (p : Γ₁.graph.Point) (l : ℝ) (hl : 0 < l) : Prop :=
  (∀ x' : Γ₂.ExtPoint,
    ((-l : ℝ) : EReal) ≤ (ψ (cfPoint Γ₁ p l hl)).eval x' ∧
      (ψ (cfPoint Γ₁ p l hl)).eval x' ≤ 0) ∧
  (∀ x' : Γ₂.ExtPoint,
    ((-l : ℝ) : EReal) < (ψ (cfPoint Γ₁ p l hl)).eval x' ∧
      (ψ (cfPoint Γ₁ p l hl)).eval x' < 0 →
    IsLocallyAffineNonzeroSlope (ψ (cfPoint Γ₁ p l hl)) x')

/-- Admissibility condition from Claim 3.8 on
$H_{t_1} := \psi(\mathrm{CF}(\Gamma_1 \setminus (y_1, x], \infty))^{\odot(-1)}$: $H_{t_1}$
takes values in $[0, \infty]$ and is locally affine with nonzero integer slope at every point
where $0 < H_{t_1}(x') < \infty$. -/
def IsValidCfRayComplementLevel (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂)
    (r : Γ₁.Ray) (t₁ : ℝ) (ht₁ : 0 < t₁) : Prop :=
  (∀ x' : Γ₂.ExtPoint,
    0 ≤ (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).eval x') ∧
  (∀ x' : Γ₂.ExtPoint,
    0 < (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).eval x' ∧
      (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).eval x' < ⊤ →
    IsLocallyAffineNonzeroSlope (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹) x')

/-- Monotonicity of `IsValidCfPointLevel` under shrinking $0 < l' \le l$ via equation
`(\ref{eqn1})`. -/
lemma IsValidCfPointLevel.mono {ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂}
    {p : Γ₁.graph.Point} {l l' : ℝ} {hl : 0 < l} (hl' : 0 < l') (hle : l' ≤ l)
    (h : IsValidCfPointLevel ψ p l hl) :
    IsValidCfPointLevel ψ p l' hl' := by
  have heq : ∀ z' : Γ₂.ExtPoint,
      (ψ (cfPoint Γ₁ p l' hl')).eval z' =
        max ((ψ (cfPoint Γ₁ p l hl)).eval z') ((-l' : ℝ) : EReal) := by
    intro z'
    have h1 := congrArg ψ (cfPoint_eq_cfPointInf_add_ofReal Γ₁ p l' hl')
    have h2 := congrArg ψ (cfPoint_eq_cfPointInf_add_ofReal Γ₁ p l hl)
    rw [map_add ψ, AlgHom.commutes ψ] at h1 h2
    have he1 := congrArg (fun f : Rat Γ₂ ↦ f.eval z') h1
    have he2 := congrArg (fun f : Rat Γ₂ ↦ f.eval z') h2
    rw [Rat.eval_add, Rat.eval_algebraMap_ofReal] at he1 he2
    rw [he1, he2, max_assoc, max_eq_right (EReal.coe_le_coe_iff.mpr (by linarith))]
  refine ⟨fun x' ↦ ?_, fun x' ⟨hgt, hlt⟩ ↦ ?_⟩
  · rw [heq x']
    refine ⟨le_max_right _ _, max_le (h.1 x').2 ?_⟩
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith
  · rw [heq x'] at hgt hlt
    have hgt' : ((-l' : ℝ) : EReal) < (ψ (cfPoint Γ₁ p l hl)).eval x' := by
      rcases le_total ((ψ (cfPoint Γ₁ p l hl)).eval x') ((-l' : ℝ) : EReal) with h1 | h2
      · rw [max_eq_right h1] at hgt
        exact absurd hgt (lt_irrefl _)
      · rwa [max_eq_left h2] at hgt
    have hlt' : (ψ (cfPoint Γ₁ p l hl)).eval x' < 0 := (le_max_left _ _).trans_lt hlt
    have hgtl : ((-l : ℝ) : EReal) < (ψ (cfPoint Γ₁ p l hl)).eval x' :=
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith)) hgt'
    rcases h.2 x' ⟨hgtl, hlt'⟩ with
      ⟨e, t₀, hq, u, v, m, c, hu0, hut₀, ht₀v, hvL, hmne, hmc⟩ |
      ⟨r, t₀, hq, u, v, m, c, hu0, hut₀, ht₀v, hmne, hmc⟩
    · have h1 : -l' < (m : ℝ) * t₀.1 + c := by
        have ht₀_eq := hmc t₀.1 ⟨hut₀.le, ht₀v.le⟩
        rw [hq, ← Γ₂.graph.edgeMap_coe_Ioo e t₀, ht₀_eq, EReal.coe_lt_coe_iff] at hgt'
        exact hgt'
      let gap : ℝ := ((m : ℝ) * t₀.1 + c) - (-l')
      have hgap : 0 < gap := by dsimp [gap]; linarith
      have habsm : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hmne)
      let δ : ℝ := min ((t₀.1 - u) / 2) (min ((v - t₀.1) / 2) (gap / (2 * |(m : ℝ)|)))
      have hδ : 0 < δ := lt_min (half_pos (by linarith))
        (lt_min (half_pos (by linarith)) (div_pos hgap (by positivity)))
      have hδu : u ≤ t₀.1 - δ := by
        have : δ ≤ (t₀.1 - u) / 2 := min_le_left _ _; linarith
      have hδv : t₀.1 + δ ≤ v := by
        have : δ ≤ (v - t₀.1) / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
      have hδgap : δ ≤ gap / (2 * |(m : ℝ)|) := (min_le_right _ _).trans (min_le_right _ _)
      refine Or.inl ⟨e, t₀, hq, t₀.1 - δ, t₀.1 + δ, m, c,
        hu0.trans hδu, by linarith, by linarith, hδv.trans hvL, hmne, fun t ht ↦ ?_⟩
      have ht_uv : t ∈ Set.Icc u v := ⟨hδu.trans ht.1, ht.2.trans hδv⟩
      have hsub_t : -l' < (m : ℝ) * t + c := by
        have habs_dt : |t - t₀.1| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hprod : |(m : ℝ) * (t - t₀.1)| ≤ gap / 2 := by
          rw [abs_mul]
          calc |(m : ℝ)| * |t - t₀.1| ≤ |(m : ℝ)| * δ :=
                mul_le_mul_of_nonneg_left habs_dt habsm.le
            _ ≤ |(m : ℝ)| * (gap / (2 * |(m : ℝ)|)) :=
                mul_le_mul_of_nonneg_left hδgap habsm.le
            _ = gap / 2 := by field_simp [habsm.ne']
        have hneg_abs : -|(m : ℝ) * (t - t₀.1)| ≤ (m : ℝ) * (t - t₀.1) := neg_abs_le _
        dsimp [gap] at hprod
        linarith
      rw [heq (.finite (Γ₂.graph.edgeMap e t)), hmc t ht_uv, max_eq_left]
      rw [EReal.coe_le_coe_iff]
      linarith
    · have h1 : -l' < (m : ℝ) * t₀.1 + c := by
        have ht₀_eq := hmc t₀.1 ⟨hut₀.le, ht₀v.le⟩
        rw [hq, ← Γ₂.graph.rayMap_coe_Ioi r t₀, ht₀_eq, EReal.coe_lt_coe_iff] at hgt'
        exact hgt'
      let gap : ℝ := ((m : ℝ) * t₀.1 + c) - (-l')
      have hgap : 0 < gap := by dsimp [gap]; linarith
      have habsm : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hmne)
      let δ : ℝ := min ((t₀.1 - u) / 2) (min ((v - t₀.1) / 2) (gap / (2 * |(m : ℝ)|)))
      have hδ : 0 < δ := lt_min (half_pos (by linarith))
        (lt_min (half_pos (by linarith)) (div_pos hgap (by positivity)))
      have hδu : u ≤ t₀.1 - δ := by
        have : δ ≤ (t₀.1 - u) / 2 := min_le_left _ _; linarith
      have hδv : t₀.1 + δ ≤ v := by
        have : δ ≤ (v - t₀.1) / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
      have hδgap : δ ≤ gap / (2 * |(m : ℝ)|) := (min_le_right _ _).trans (min_le_right _ _)
      refine Or.inr ⟨r, t₀, hq, t₀.1 - δ, t₀.1 + δ, m, c,
        hu0.trans hδu, by linarith, by linarith, hmne, fun t ht ↦ ?_⟩
      have ht_uv : t ∈ Set.Icc u v := ⟨hδu.trans ht.1, ht.2.trans hδv⟩
      have hsub_t : -l' < (m : ℝ) * t + c := by
        have habs_dt : |t - t₀.1| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hprod : |(m : ℝ) * (t - t₀.1)| ≤ gap / 2 := by
          rw [abs_mul]
          calc |(m : ℝ)| * |t - t₀.1| ≤ |(m : ℝ)| * δ :=
                mul_le_mul_of_nonneg_left habs_dt habsm.le
            _ ≤ |(m : ℝ)| * (gap / (2 * |(m : ℝ)|)) :=
                mul_le_mul_of_nonneg_left hδgap habsm.le
            _ = gap / 2 := by field_simp [habsm.ne']
        have hneg_abs : -|(m : ℝ) * (t - t₀.1)| ≤ (m : ℝ) * (t - t₀.1) := neg_abs_le _
        dsimp [gap] at hprod
        linarith
      rw [heq (.finite (Γ₂.graph.rayMap r t)), hmc t ht_uv, max_eq_left]
      rw [EReal.coe_le_coe_iff]
      linarith

/-- Monotonicity of `IsValidCfRayComplementLevel` under increasing $t_0 \le t_1$ via equation
`(\ref{eqn2})`. -/
lemma IsValidCfRayComplementLevel.mono {ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂}
    {r : Γ₁.Ray} {t₀ t₁ : ℝ} {ht₀ : 0 < t₀} (ht₁ : 0 < t₁) (hle : t₀ ≤ t₁)
    (h : IsValidCfRayComplementLevel ψ r t₀ ht₀) :
    IsValidCfRayComplementLevel ψ r t₁ ht₁ := by
  have heq : ∀ z' : Γ₂.ExtPoint,
      (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).eval z' =
        max (((-(t₁ - t₀) : ℝ) : EReal) +
          (ψ (cfRayComplement Γ₁ r t₀ ht₀)⁻¹).eval z') 0 := by
    intro z'
    have hrel := congrArg ψ (cfRayComplement_inv_relation Γ₁ r ht₀ hle)
    rw [map_add ψ, map_one ψ, Algebra.smul_def, map_mul ψ, AlgHom.commutes ψ,
      ← Algebra.smul_def] at hrel
    have h1 := congrArg (fun f : Rat Γ₂ ↦ f.eval z') hrel
    rw [Rat.eval_add, Rat.eval_smul_ofReal, Rat.eval_one] at h1
    exact h1.symm
  refine ⟨fun x' ↦ by rw [heq x']; exact le_max_right _ _, fun x' ⟨hgt, hlt⟩ ↦ ?_⟩
  rw [heq x'] at hgt hlt
  have hgt' : ((t₁ - t₀ : ℝ) : EReal) < (ψ (cfRayComplement Γ₁ r t₀ ht₀)⁻¹).eval x' := by
    rcases le_total (((-(t₁ - t₀) : ℝ) : EReal) +
        (ψ (cfRayComplement Γ₁ r t₀ ht₀)⁻¹).eval x') 0 with h1 | h2
    · rw [max_eq_right h1] at hgt; exact absurd hgt (lt_irrefl _)
    · rw [max_eq_left h2] at hgt
      cases hv : (ψ (cfRayComplement Γ₁ r t₀ ht₀)⁻¹).eval x' with
      | bot => rw [hv] at hgt; cases hgt
      | top => exact EReal.coe_lt_top _
      | coe c =>
        rw [hv, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hgt
        rw [EReal.coe_lt_coe_iff]; linarith
  have hlt' : (ψ (cfRayComplement Γ₁ r t₀ ht₀)⁻¹).eval x' < ⊤ := by
    rcases le_total (((-(t₁ - t₀) : ℝ) : EReal) +
        (ψ (cfRayComplement Γ₁ r t₀ ht₀)⁻¹).eval x') 0 with h1 | h2
    · rw [max_eq_right h1] at hgt; exact absurd hgt (lt_irrefl _)
    · rw [max_eq_left h2] at hlt
      cases hv : (ψ (cfRayComplement Γ₁ r t₀ ht₀)⁻¹).eval x' with
      | bot => exact bot_lt_top
      | coe c => exact EReal.coe_lt_top c
      | top => rw [hv, EReal.coe_add_top] at hlt; exact absurd hlt (lt_irrefl _)
  have hgt0 : 0 < (ψ (cfRayComplement Γ₁ r t₀ ht₀)⁻¹).eval x' :=
    lt_of_le_of_lt (by rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith) hgt'
  rcases h.2 x' ⟨hgt0, hlt'⟩ with
    ⟨e, t_e, hq, u, v, m, c, hu0, hut₀, ht₀v, hvL, hmne, hmc⟩ |
    ⟨r', t_r, hq, u, v, m, c, hu0, hut₀, ht₀v, hmne, hmc⟩
  · have h1 : t₁ - t₀ < (m : ℝ) * t_e.1 + c := by
      have ht_eq := hmc t_e.1 ⟨hut₀.le, ht₀v.le⟩
      rw [hq, ← Γ₂.graph.edgeMap_coe_Ioo e t_e, ht_eq, EReal.coe_lt_coe_iff] at hgt'
      exact hgt'
    let gap : ℝ := ((m : ℝ) * t_e.1 + c) - (t₁ - t₀)
    have hgap : 0 < gap := by dsimp [gap]; linarith
    have habsm : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hmne)
    let δ : ℝ := min ((t_e.1 - u) / 2) (min ((v - t_e.1) / 2) (gap / (2 * |(m : ℝ)|)))
    have hδ : 0 < δ := lt_min (half_pos (by linarith))
      (lt_min (half_pos (by linarith)) (div_pos hgap (by positivity)))
    have hδu : u ≤ t_e.1 - δ := by
      have : δ ≤ (t_e.1 - u) / 2 := min_le_left _ _; linarith
    have hδv : t_e.1 + δ ≤ v := by
      have : δ ≤ (v - t_e.1) / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
    have hδgap : δ ≤ gap / (2 * |(m : ℝ)|) := (min_le_right _ _).trans (min_le_right _ _)
    refine Or.inl ⟨e, t_e, hq, t_e.1 - δ, t_e.1 + δ, m, c - (t₁ - t₀),
      hu0.trans hδu, by linarith, by linarith, hδv.trans hvL, hmne, fun t ht ↦ ?_⟩
    have ht_uv : t ∈ Set.Icc u v := ⟨hδu.trans ht.1, ht.2.trans hδv⟩
    have hsub_t : t₁ - t₀ < (m : ℝ) * t + c := by
      have habs_dt : |t - t_e.1| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hprod : |(m : ℝ) * (t - t_e.1)| ≤ gap / 2 := by
        rw [abs_mul]
        calc |(m : ℝ)| * |t - t_e.1| ≤ |(m : ℝ)| * δ :=
              mul_le_mul_of_nonneg_left habs_dt habsm.le
          _ ≤ |(m : ℝ)| * (gap / (2 * |(m : ℝ)|)) :=
              mul_le_mul_of_nonneg_left hδgap habsm.le
          _ = gap / 2 := by field_simp [habsm.ne']
      have hneg_abs : -|(m : ℝ) * (t - t_e.1)| ≤ (m : ℝ) * (t - t_e.1) := neg_abs_le _
      dsimp [gap] at hprod
      linarith
    rw [heq (.finite (Γ₂.graph.edgeMap e t)), hmc t ht_uv, ← EReal.coe_add, max_eq_left]
    · rw [EReal.coe_eq_coe_iff]; ring
    · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith
  · have h1 : t₁ - t₀ < (m : ℝ) * t_r.1 + c := by
      have ht_eq := hmc t_r.1 ⟨hut₀.le, ht₀v.le⟩
      rw [hq, ← Γ₂.graph.rayMap_coe_Ioi r' t_r, ht_eq, EReal.coe_lt_coe_iff] at hgt'
      exact hgt'
    let gap : ℝ := ((m : ℝ) * t_r.1 + c) - (t₁ - t₀)
    have hgap : 0 < gap := by dsimp [gap]; linarith
    have habsm : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hmne)
    let δ : ℝ := min ((t_r.1 - u) / 2) (min ((v - t_r.1) / 2) (gap / (2 * |(m : ℝ)|)))
    have hδ : 0 < δ := lt_min (half_pos (by linarith))
      (lt_min (half_pos (by linarith)) (div_pos hgap (by positivity)))
    have hδu : u ≤ t_r.1 - δ := by
      have : δ ≤ (t_r.1 - u) / 2 := min_le_left _ _; linarith
    have hδv : t_r.1 + δ ≤ v := by
      have : δ ≤ (v - t_r.1) / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
    have hδgap : δ ≤ gap / (2 * |(m : ℝ)|) := (min_le_right _ _).trans (min_le_right _ _)
    refine Or.inr ⟨r', t_r, hq, t_r.1 - δ, t_r.1 + δ, m, c - (t₁ - t₀),
      hu0.trans hδu, by linarith, by linarith, hmne, fun t ht ↦ ?_⟩
    have ht_uv : t ∈ Set.Icc u v := ⟨hδu.trans ht.1, ht.2.trans hδv⟩
    have hsub_t : t₁ - t₀ < (m : ℝ) * t + c := by
      have habs_dt : |t - t_r.1| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hprod : |(m : ℝ) * (t - t_r.1)| ≤ gap / 2 := by
        rw [abs_mul]
        calc |(m : ℝ)| * |t - t_r.1| ≤ |(m : ℝ)| * δ :=
              mul_le_mul_of_nonneg_left habs_dt habsm.le
          _ ≤ |(m : ℝ)| * (gap / (2 * |(m : ℝ)|)) :=
              mul_le_mul_of_nonneg_left hδgap habsm.le
          _ = gap / 2 := by field_simp [habsm.ne']
      have hneg_abs : -|(m : ℝ) * (t - t_r.1)| ≤ (m : ℝ) * (t - t_r.1) := neg_abs_le _
      dsimp [gap] at hprod
      linarith
    rw [heq (.finite (Γ₂.graph.rayMap r' t)), hmc t ht_uv, ← EReal.coe_add, max_eq_left]
    · rw [EReal.coe_eq_coe_iff]; ring
    · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith

end ValidLevels

/-! ### 2. Metric-Graph Geodesics & Finite Metric Spheres -/

section MetricGraphSpheres

private lemma segWalk_exists_mid {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    [Fact G.IsPreconnected] {x z : G.Point} (γ : G.SegWalk x z)
    {d : ℝ} (hd0 : 0 ≤ d) (hdγ : d ≤ γ.length) :
    ∃ y : G.Point, dist x y ≤ d ∧ dist y z ≤ γ.length - d := by
  induction γ generalizing d with
  | nil x =>
    simp only [SegWalk.length_nil] at hdγ
    have hd : d = 0 := le_antisymm hdγ hd0
    subst hd
    exact ⟨x, by simp, by simp⟩
  | edgeSeg e s t hs ht rest ih =>
    simp only [SegWalk.length_edgeSeg] at hdγ ⊢
    by_cases h1 : d ≤ |t - s|
    · let u := if s ≤ t then s + d else s - d
      have hu : u ∈ Set.Icc 0 (G.edgeLen e) := by
        dsimp [u]; split_ifs with hst
        · rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h1
          exact ⟨by linarith [hs.1], by linarith [ht.2]⟩
        · push Not at hst
          rw [abs_of_neg (sub_neg.mpr hst)] at h1
          exact ⟨by linarith [ht.1], by linarith [hs.2]⟩
      refine ⟨G.edgeMap e u, ?_, ?_⟩
      · refine (G.dist_edgeMap_le e s u).trans ?_
        dsimp [u]; split_ifs with hst
        · rw [add_sub_cancel_left, abs_of_nonneg hd0]
        · rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hd0]
      · have h2 : dist (G.edgeMap e u) (G.edgeMap e t) ≤ |t - u| := G.dist_edgeMap_le e u t
        have h3 := G.dist_le_segWalk_length rest
        have h4 : |t - u| = |t - s| - d := by
          dsimp [u]; split_ifs with hst
          · rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h1 ⊢
            rw [abs_of_nonneg (by linarith)]; ring
          · push Not at hst
            rw [abs_of_neg (sub_neg.mpr hst)] at h1 ⊢
            rw [abs_of_nonpos (by linarith)]; ring
        exact le_trans (dist_triangle (G.edgeMap e u) (G.edgeMap e t) _) (by linarith)
    · push Not at h1
      obtain ⟨y, hy1, hy2⟩ := ih (d := d - |t - s|) (by linarith) (by linarith)
      refine ⟨y, ?_, by linarith⟩
      have h0 : dist (G.edgeMap e s) (G.edgeMap e t) ≤ |t - s| := G.dist_edgeMap_le e s t
      linarith [dist_triangle (G.edgeMap e s) (G.edgeMap e t) y]
  | raySeg r s t hs ht rest ih =>
    simp only [SegWalk.length_raySeg] at hdγ ⊢
    by_cases h1 : d ≤ |t - s|
    · let u := if s ≤ t then s + d else s - d
      have hu : 0 ≤ u := by
        dsimp [u]; split_ifs with hst
        · linarith
        · push Not at hst
          rw [abs_of_neg (sub_neg.mpr hst)] at h1
          linarith
      refine ⟨G.rayMap r u, ?_, ?_⟩
      · refine (G.dist_rayMap_le r s u).trans ?_
        dsimp [u]; split_ifs with hst
        · rw [add_sub_cancel_left, abs_of_nonneg hd0]
        · rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hd0]
      · have h2 : dist (G.rayMap r u) (G.rayMap r t) ≤ |t - u| := G.dist_rayMap_le r u t
        have h3 := G.dist_le_segWalk_length rest
        have h4 : |t - u| = |t - s| - d := by
          dsimp [u]; split_ifs with hst
          · rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h1 ⊢
            rw [abs_of_nonneg (by linarith)]; ring
          · push Not at hst
            rw [abs_of_neg (sub_neg.mpr hst)] at h1 ⊢
            rw [abs_of_nonpos (by linarith)]; ring
        exact le_trans (dist_triangle (G.rayMap r u) (G.rayMap r t) _) (by linarith)
    · push Not at h1
      obtain ⟨y, hy1, hy2⟩ := ih (d := d - |t - s|) (by linarith) (by linarith)
      refine ⟨y, ?_, by linarith⟩
      have h0 : dist (G.rayMap r s) (G.rayMap r t) ≤ |t - s| := G.dist_rayMap_le r s t
      linarith [dist_triangle (G.rayMap r s) (G.rayMap r t) y]

private lemma isCompact_closedBall_tropicalCurve (Γ : TropicalCurve.{u})
    (x : Γ.graph.Point) (d : ℝ) :
    IsCompact (Metric.closedBall x d) := by
  let R : ℝ := max 0 d + 1 + ∑ r : Γ.Ray, dist x (.vertex (Γ.graph.rayOrigin r))
  let K : Set Γ.graph.Point :=
    (⋃ v : Γ.V, {(.vertex v : Γ.graph.Point)}) ∪
      ((⋃ e : Γ.BEdge, Γ.graph.closedEdgeSet e) ∪
        ⋃ r : Γ.Ray, Γ.graph.rayMap r '' Set.Icc 0 R)
  have hK_comp : IsCompact K := by
    refine (isCompact_iUnion fun _ ↦ isCompact_singleton).union
      ((isCompact_iUnion fun e ↦ Γ.graph.isCompact_closedEdgeSet e).union
        (isCompact_iUnion fun r ↦ isCompact_Icc.image (Γ.graph.continuous_rayMap r)))
  have hsub : Metric.closedBall x d ⊆ K := by
    intro y hy
    rw [Metric.mem_closedBall, dist_comm] at hy
    cases y with
    | vertex v =>
      exact Or.inl (Set.mem_iUnion.mpr ⟨v, rfl⟩)
    | edge e t =>
      exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨e, t.1, ⟨t.2.1.le, t.2.2.le⟩,
        Γ.graph.edgeMap_coe_Ioo e t⟩))
    | ray r t =>
      refine Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨r, t.1, ⟨t.2.le, ?_⟩,
        Γ.graph.rayMap_coe_Ioi r t⟩))
      by_cases hx_mem : x ∈ Γ.graph.openRaySet r
      · rcases hx_mem with ⟨s, hs_eq⟩
        have hs_orig : dist x (.vertex (Γ.graph.rayOrigin r)) = s.1 := by
          rw [← hs_eq, ← Γ.graph.rayMap_coe_Ioi r s, ← Γ.graph.rayMap_zero,
            Γ.graph.dist_rayMap_eq_abs_sub r s.2.le le_rfl, zero_sub, abs_neg,
            abs_of_nonneg s.2.le]
        have hs_le_sum : s.1 ≤ ∑ r' : Γ.Ray, dist x (.vertex (Γ.graph.rayOrigin r')) := by
          rw [← hs_orig]
          exact Finset.single_le_sum
            (f := fun r' : Γ.Ray ↦ dist x (.vertex (Γ.graph.rayOrigin r')))
            (fun _ _ ↦ dist_nonneg) (Finset.mem_univ r)
        rw [← hs_eq, ← Γ.graph.rayMap_coe_Ioi r s, ← Γ.graph.rayMap_coe_Ioi r t,
          Γ.graph.dist_rayMap_eq_abs_sub r s.2.le t.2.le] at hy
        have habs : t.1 - s.1 ≤ |t.1 - s.1| := le_abs_self _
        have hd_le : d ≤ max 0 d := le_max_right 0 d
        dsimp [R]; linarith
      · have hle := Γ.graph.le_dist_ray_of_notMem_openRaySet r t hx_mem
        rw [dist_comm] at hle
        have hsum_nonneg : 0 ≤ ∑ r' : Γ.Ray, dist x (.vertex (Γ.graph.rayOrigin r')) :=
          Finset.sum_nonneg fun _ _ ↦ dist_nonneg (α := Γ.graph.Point)
        have hd_le : d ≤ max 0 d := le_max_right 0 d
        dsimp [R]; linarith
  exact hK_comp.of_isClosed_subset Metric.isClosed_closedBall hsub

/-- Geodesic intermediate-point property on a tropical curve: for any $x, q \in \Gamma \setminus
\Gamma_\infty$ and $0 \le d \le \mathrm{dist}(x, q)$, there exists
$y \in \Gamma \setminus \Gamma_\infty$ with $\mathrm{dist}(x, y) = d$ and
$\mathrm{dist}(x, q) = d + \mathrm{dist}(y, q)$. -/
theorem TropicalCurve.exists_mid_dist_eq (Γ : TropicalCurve.{u})
    (x q : Γ.graph.Point) {d : ℝ} (hd0 : 0 ≤ d) (hdq : d ≤ dist x q) :
    ∃ y : Γ.graph.Point, dist x y = d ∧ dist x q = d + dist y q := by
  have hseq : ∀ n : ℕ, ∃ y : Γ.graph.Point,
      y ∈ Metric.closedBall x d ∧ dist y q ≤ dist x q - d + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨γ, hγ⟩ := Γ.graph.exists_segWalk_length_lt x q
      (by linarith : dist x q < dist x q + 1 / ((n : ℝ) + 1))
    have hdγ : d ≤ γ.length := hdq.trans (Γ.graph.dist_le_segWalk_length γ)
    obtain ⟨y, hy1, hy2⟩ := segWalk_exists_mid γ hd0 hdγ
    exact ⟨y, by rw [Metric.mem_closedBall, dist_comm]; exact hy1, by linarith⟩
  choose y hy_ball hy_dist using hseq
  obtain ⟨y₀, hy₀_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_closedBall_tropicalCurve Γ x d).tendsto_subseq hy_ball
  rw [Metric.mem_closedBall, dist_comm] at hy₀_mem
  have hlim : Tendsto (fun n : ℕ ↦ dist (y (φ n)) q) atTop (𝓝 (dist y₀ q)) :=
    hφ_tendsto.dist tendsto_const_nhds
  have hbound : Tendsto (fun n : ℕ ↦ dist x q - d + 1 / ((φ n : ℝ) + 1)) atTop
      (𝓝 (dist x q - d)) := by
    simpa [one_div] using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
  have hy₀_q : dist y₀ q ≤ dist x q - d :=
    le_of_tendsto_of_tendsto hlim hbound (Eventually.of_forall fun n ↦ hy_dist (φ n))
  have htri := dist_triangle x y₀ q
  refine ⟨y₀, by linarith, by linarith⟩

/-- Finiteness of every metric sphere $\{y \in \Gamma \setminus \Gamma_\infty \mid
\mathrm{dist}(x, y) = d\}$. -/
theorem TropicalCurve.finite_sphere (Γ : TropicalCurve.{u})
    (x : Γ.graph.Point) {d : ℝ} :
    { y : Γ.graph.Point | dist x y = d }.Finite := by
  classical
  let sE : Γ.BEdge → ℝ := fun e ↦
    if hx : x ∈ Γ.graph.openEdgeSet e then (Classical.choose hx).1 else 0
  let gapE : Γ.BEdge → ℝ := fun e ↦
    Γ.graph.edgeLen e + dist (.vertex (Γ.graph.src e) : Γ.graph.Point)
      (.vertex (Γ.graph.tgt e)) - d
  let S_V : Set Γ.graph.Point :=
    (fun v : Γ.V ↦ (.vertex v : Γ.graph.Point)) '' Set.univ
  let S_E : Set Γ.graph.Point :=
    ⋃ e : Γ.BEdge,
      { Γ.graph.edgeMap e (d - dist x (.vertex (Γ.graph.src e))),
        Γ.graph.edgeMap e (Γ.graph.edgeLen e - (d - dist x (.vertex (Γ.graph.tgt e)))),
        Γ.graph.edgeMap e (sE e + d),
        Γ.graph.edgeMap e (sE e - d),
        Γ.graph.edgeMap e (sE e + gapE e),
        Γ.graph.edgeMap e (sE e - gapE e) }
  let S_R : Set Γ.graph.Point :=
    ⋃ r : Γ.Ray,
      { Γ.graph.rayMap r (d - dist x (.vertex (Γ.graph.rayOrigin r))),
        Γ.graph.rayMap r (dist x (.vertex (Γ.graph.rayOrigin r)) + d),
        Γ.graph.rayMap r (dist x (.vertex (Γ.graph.rayOrigin r)) - d) }
  have hfin : (S_V ∪ (S_E ∪ S_R)).Finite :=
    (Set.finite_univ.image _).union
      ((Set.finite_iUnion fun _ ↦
          (((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _).union
        (Set.finite_iUnion fun _ ↦
          ((Set.finite_singleton _).insert _).insert _))
  refine hfin.subset fun y hy ↦ ?_
  rw [Set.mem_ofPred_eq] at hy
  cases y with
  | vertex v =>
    exact Or.inl ⟨v, Set.mem_univ v, rfl⟩
  | edge e t =>
    refine Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨e, ?_⟩))
    by_cases hx_mem : x ∈ Γ.graph.openEdgeSet e
    · have hs_eq : (.edge e (Classical.choose hx_mem) : Γ.graph.Point) = x :=
        Classical.choose_spec hx_mem
      have hsE : sE e = (Classical.choose hx_mem).1 := by
        dsimp [sE]; split_ifs; rfl
      have hdist := Γ.graph.dist_edgeMap_eq_min e
        ⟨(Classical.choose hx_mem).2.1.le, (Classical.choose hx_mem).2.2.le⟩
        ⟨t.2.1.le, t.2.2.le⟩
      rw [Γ.graph.edgeMap_coe_Ioo, hs_eq, Γ.graph.edgeMap_coe_Ioo, hy, ← hsE] at hdist
      rcases min_cases |t.1 - sE e|
          (Γ.graph.edgeLen e - |t.1 - sE e| +
            dist (.vertex (Γ.graph.src e) : Γ.graph.Point) (.vertex (Γ.graph.tgt e))) with
        ⟨h1, _⟩ | ⟨h2, _⟩
      · rw [h1] at hdist
        rcases lt_or_ge (sE e) t.1 with hst | hts
        · rw [abs_of_nonneg (sub_nonneg.mpr hst.le)] at hdist
          have ht_eq : t.1 = sE e + d := by linarith
          right; right; left
          rw [← ht_eq, Γ.graph.edgeMap_coe_Ioo]
        · rw [abs_of_nonpos (sub_nonpos.mpr hts)] at hdist
          have ht_eq : t.1 = sE e - d := by linarith
          right; right; right; left
          rw [← ht_eq, Γ.graph.edgeMap_coe_Ioo]
      · rw [h2] at hdist
        rcases lt_or_ge (sE e) t.1 with hst | hts
        · rw [abs_of_nonneg (sub_nonneg.mpr hst.le)] at hdist
          have ht_eq : t.1 = sE e + gapE e := by dsimp [gapE]; linarith
          right; right; right; right; left
          rw [← ht_eq, Γ.graph.edgeMap_coe_Ioo]
        · rw [abs_of_nonpos (sub_nonpos.mpr hts)] at hdist
          have ht_eq : t.1 = sE e - gapE e := by dsimp [gapE]; linarith
          right; right; right; right; right
          rw [Set.mem_singleton_iff, ← ht_eq, Γ.graph.edgeMap_coe_Ioo]
    · have h1 : dist x (.edge e t) ≤
          min (dist x (.vertex (Γ.graph.src e)) + t.1)
            (dist x (.vertex (Γ.graph.tgt e)) + (Γ.graph.edgeLen e - t.1)) := by
        refine le_min ?_ ?_
        · calc dist x (.edge e t) ≤
                dist x (.vertex (Γ.graph.src e)) +
                  dist (.vertex (Γ.graph.src e) : Γ.graph.Point) (.edge e t) := dist_triangle _ _ _
            _ ≤ dist x (.vertex (Γ.graph.src e)) + t.1 := by
                refine add_le_add le_rfl ?_
                rw [← Γ.graph.edgeMap_coe_Ioo e t, ← Γ.graph.edgeMap_zero]
                exact (Γ.graph.dist_edgeMap_le e 0 t.1).trans
                  (by rw [sub_zero, abs_of_nonneg t.2.1.le])
        · calc dist x (.edge e t) ≤
                dist x (.vertex (Γ.graph.tgt e)) +
                  dist (.vertex (Γ.graph.tgt e) : Γ.graph.Point) (.edge e t) := dist_triangle _ _ _
            _ ≤ dist x (.vertex (Γ.graph.tgt e)) + (Γ.graph.edgeLen e - t.1) := by
                refine add_le_add le_rfl ?_
                rw [← Γ.graph.edgeMap_coe_Ioo e t, ← Γ.graph.edgeMap_edgeLen]
                exact (Γ.graph.dist_edgeMap_le e (Γ.graph.edgeLen e) t.1).trans
                  (by rw [abs_of_nonpos (sub_nonpos.mpr t.2.2.le), neg_sub])
      have h2 : min (dist x (.vertex (Γ.graph.src e)) + t.1)
            (dist x (.vertex (Γ.graph.tgt e)) + (Γ.graph.edgeLen e - t.1)) ≤
          dist x (.edge e t) := by
        let g : Γ.BEdge → ℝ → ℝ := fun e' u ↦
          if e' = e then min (dist x (.vertex (Γ.graph.src e)) + u)
            (dist x (.vertex (Γ.graph.tgt e)) + (Γ.graph.edgeLen e - u))
          else dist x (Γ.graph.edgeMap e' u)
        let f := Γ.graph.mkFun (fun w ↦ dist x (.vertex w)) g
          (fun r' u ↦ dist x (Γ.graph.rayMap r' u))
        have hE0 : ∀ e', g e' 0 = dist x (.vertex (Γ.graph.src e')) := by
          intro e'; dsimp [g]; split_ifs with he
          · subst e'
            rw [add_zero, sub_zero, min_eq_left]
            calc dist x (.vertex (Γ.graph.src e)) ≤
                  dist x (.vertex (Γ.graph.tgt e)) +
                    dist (.vertex (Γ.graph.tgt e) : Γ.graph.Point) (.vertex (Γ.graph.src e)) :=
                      dist_triangle _ _ _
              _ ≤ dist x (.vertex (Γ.graph.tgt e)) + Γ.graph.edgeLen e := by
                  refine add_le_add le_rfl ?_
                  rw [← Γ.graph.edgeMap_edgeLen, ← Γ.graph.edgeMap_zero]
                  exact (Γ.graph.dist_edgeMap_le e (Γ.graph.edgeLen e) 0).trans
                    (by rw [zero_sub, abs_neg, abs_of_nonneg (Γ.graph.edgeLen_nonneg e)])
          · rw [Γ.graph.edgeMap_zero]
        have hEl : ∀ e', g e' (Γ.graph.edgeLen e') = dist x (.vertex (Γ.graph.tgt e')) := by
          intro e'; dsimp [g]; split_ifs with he
          · subst e'
            rw [sub_self, add_zero, min_eq_right]
            calc dist x (.vertex (Γ.graph.tgt e)) ≤
                  dist x (.vertex (Γ.graph.src e)) +
                    dist (.vertex (Γ.graph.src e) : Γ.graph.Point) (.vertex (Γ.graph.tgt e)) :=
                      dist_triangle _ _ _
              _ ≤ dist x (.vertex (Γ.graph.src e)) + Γ.graph.edgeLen e := by
                  refine add_le_add le_rfl ?_
                  rw [← Γ.graph.edgeMap_zero, ← Γ.graph.edgeMap_edgeLen]
                  exact (Γ.graph.dist_edgeMap_le e 0 (Γ.graph.edgeLen e)).trans
                    (by rw [sub_zero, abs_of_nonneg (Γ.graph.edgeLen_nonneg e)])
          · rw [Γ.graph.edgeMap_edgeLen]
        have hR0 : ∀ r',
            dist x (Γ.graph.rayMap r' 0) = dist x (.vertex (Γ.graph.rayOrigin r')) := by
          intro r'; rw [Γ.graph.rayMap_zero]
        have hlip := Γ.graph.abs_sub_le_dist_of_edge_ray_lipschitz (f := f)
          (fun e' s hs t' ht' ↦ by
            dsimp [f]
            rw [Γ.graph.mkFun_edgeMap _ _ _ e' (hE0 e') (hEl e') hs,
              Γ.graph.mkFun_edgeMap _ _ _ e' (hE0 e') (hEl e') ht']
            dsimp [g]; split_ifs with he
            · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
              · rw [add_sub_add_left_eq_sub, abs_sub_comm]
              · rw [add_sub_add_left_eq_sub, sub_sub_sub_cancel_left]
                exact abs_sub_comm s t' ▸ le_rfl
            · rw [dist_comm x (Γ.graph.edgeMap e' t'), dist_comm x (Γ.graph.edgeMap e' s)]
              exact (abs_dist_sub_le (Γ.graph.edgeMap e' t') (Γ.graph.edgeMap e' s) x).trans
                (by rw [dist_comm]; exact Γ.graph.dist_edgeMap_le e' s t'))
          (fun r' s hs t' ht' ↦ by
            dsimp [f]
            rw [Γ.graph.mkFun_rayMap _ _ _ r' (hR0 r') hs,
              Γ.graph.mkFun_rayMap _ _ _ r' (hR0 r') ht',
              dist_comm x (Γ.graph.rayMap r' t'), dist_comm x (Γ.graph.rayMap r' s)]
            exact (abs_dist_sub_le (Γ.graph.rayMap r' t') (Γ.graph.rayMap r' s) x).trans
              (by rw [dist_comm]; exact Γ.graph.dist_rayMap_le r' s t'))
          x (.edge e t)
        have hfx : f x = 0 := by
          cases x with
          | vertex v => simp [f]
          | ray r' s => simp [f]
          | edge e' s =>
            have hne : e' ≠ e := fun h ↦ hx_mem (h ▸ Γ.graph.edge_mem_openEdgeSet e' s)
            dsimp [f, g]
            split_ifs with h
            · exact absurd h hne
            · simp
        have hfy : f (.edge e t) = min (dist x (.vertex (Γ.graph.src e)) + t.1)
            (dist x (.vertex (Γ.graph.tgt e)) + (Γ.graph.edgeLen e - t.1)) := by
          simp [f, g]
        rw [hfy, hfx, sub_zero] at hlip
        exact (le_abs_self _).trans hlip
      rw [hy] at h1 h2
      have hmin : min (dist x (.vertex (Γ.graph.src e)) + t.1)
          (dist x (.vertex (Γ.graph.tgt e)) + (Γ.graph.edgeLen e - t.1)) = d :=
        le_antisymm h2 h1
      rcases min_cases (dist x (.vertex (Γ.graph.src e)) + t.1)
          (dist x (.vertex (Γ.graph.tgt e)) + (Γ.graph.edgeLen e - t.1)) with ⟨h_l, _⟩ | ⟨h_r, _⟩
      · left
        have ht_eq : t.1 = d - dist x (.vertex (Γ.graph.src e)) := by linarith
        rw [← ht_eq, Γ.graph.edgeMap_coe_Ioo]
      · right; left
        have ht_eq : t.1 = Γ.graph.edgeLen e - (d - dist x (.vertex (Γ.graph.tgt e))) := by linarith
        rw [← ht_eq, Γ.graph.edgeMap_coe_Ioo]
  | ray r t =>
    refine Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨r, ?_⟩))
    by_cases hx_mem : x ∈ Γ.graph.openRaySet r
    · rcases hx_mem with ⟨s, hs_eq⟩
      have hs_orig : dist x (.vertex (Γ.graph.rayOrigin r)) = s.1 := by
        rw [← hs_eq, ← Γ.graph.rayMap_coe_Ioi r s, ← Γ.graph.rayMap_zero,
          Γ.graph.dist_rayMap_eq_abs_sub r s.2.le le_rfl, zero_sub, abs_neg,
          abs_of_nonneg s.2.le]
      rw [← hs_eq, ← Γ.graph.rayMap_coe_Ioi r s, ← Γ.graph.rayMap_coe_Ioi r t,
        Γ.graph.dist_rayMap_eq_abs_sub r s.2.le t.2.le] at hy
      rcases lt_or_ge s.1 t.1 with hst | hts
      · rw [abs_of_nonneg (sub_nonneg.mpr hst.le)] at hy
        have ht_eq : t.1 = dist x (.vertex (Γ.graph.rayOrigin r)) + d := by linarith
        right; left
        rw [← ht_eq, Γ.graph.rayMap_coe_Ioi]
      · rw [abs_of_nonpos (sub_nonpos.mpr hts)] at hy
        have ht_eq : t.1 = dist x (.vertex (Γ.graph.rayOrigin r)) - d := by linarith
        right; right
        rw [Set.mem_singleton_iff, ← ht_eq, Γ.graph.rayMap_coe_Ioi]
    · have h1 : dist x (.ray r t) ≤
          dist x (.vertex (Γ.graph.rayOrigin r)) + t.1 := by
        calc dist x (.ray r t) ≤
              dist x (.vertex (Γ.graph.rayOrigin r)) +
                dist (MetricGraph.Point.vertex (Γ.graph.rayOrigin r))
                  (MetricGraph.Point.ray r t) := dist_triangle _ _ _
          _ = dist x (.vertex (Γ.graph.rayOrigin r)) + t.1 := by
              rw [← Γ.graph.rayMap_coe_Ioi r t, ← Γ.graph.rayMap_zero,
                Γ.graph.dist_rayMap_eq_abs_sub r le_rfl t.2.le, sub_zero, abs_of_nonneg t.2.le]
      have h2 : dist x (.vertex (Γ.graph.rayOrigin r)) + t.1 ≤
          dist x (.ray r t) := by
        let f := Γ.graph.mkFun
          (fun w ↦ dist x (.vertex w))
          (fun e u ↦ dist x (Γ.graph.edgeMap e u))
          (fun r' u ↦ if r' = r then dist x (.vertex (Γ.graph.rayOrigin r)) + u
            else dist x (Γ.graph.rayMap r' u))
        have hE0 : ∀ e, dist x (Γ.graph.edgeMap e 0) = dist x (.vertex (Γ.graph.src e)) := by
          intro e; rw [Γ.graph.edgeMap_zero]
        have hEl : ∀ e, dist x (Γ.graph.edgeMap e (Γ.graph.edgeLen e)) =
            dist x (.vertex (Γ.graph.tgt e)) := by
          intro e; rw [Γ.graph.edgeMap_edgeLen]
        have hR0 : ∀ r', (if r' = r then dist x (.vertex (Γ.graph.rayOrigin r)) + 0
            else dist x (Γ.graph.rayMap r' 0)) = dist x (.vertex (Γ.graph.rayOrigin r')) := by
          intro r'; split_ifs with hr
          · subst hr; ring
          · rw [Γ.graph.rayMap_zero]
        have hlip := Γ.graph.abs_sub_le_dist_of_edge_ray_lipschitz (f := f)
          (fun e s hs t' ht' ↦ by
            dsimp [f]
            rw [Γ.graph.mkFun_edgeMap _ _ _ e (hE0 e) (hEl e) hs,
              Γ.graph.mkFun_edgeMap _ _ _ e (hE0 e) (hEl e) ht',
              dist_comm x (Γ.graph.edgeMap e t'), dist_comm x (Γ.graph.edgeMap e s)]
            exact (abs_dist_sub_le (Γ.graph.edgeMap e t') (Γ.graph.edgeMap e s) x).trans
              (by rw [dist_comm]; exact Γ.graph.dist_edgeMap_le e s t'))
          (fun r' s hs t' ht' ↦ by
            dsimp [f]
            rw [Γ.graph.mkFun_rayMap _ _ _ r' (hR0 r') hs,
              Γ.graph.mkFun_rayMap _ _ _ r' (hR0 r') ht']
            split_ifs with hr
            · simp [abs_sub_comm]
            · rw [dist_comm x (Γ.graph.rayMap r' t'), dist_comm x (Γ.graph.rayMap r' s)]
              exact (abs_dist_sub_le (Γ.graph.rayMap r' t') (Γ.graph.rayMap r' s) x).trans
                (by rw [dist_comm]; exact Γ.graph.dist_rayMap_le r' s t'))
          x (.ray r t)
        have hfx : f x = 0 := by
          cases x with
          | vertex v => simp [f]
          | edge e s => simp [f]
          | ray r' s =>
            have hne : r' ≠ r := fun h ↦ hx_mem (h ▸ Γ.graph.ray_mem_openRaySet r' s)
            dsimp [f]
            split_ifs with h
            · exact absurd h hne
            · simp
        have hfy : f (.ray r t) = dist x (.vertex (Γ.graph.rayOrigin r)) + t.1 := by
          simp [f]
        rw [hfy, hfx, sub_zero] at hlip
        exact (le_abs_self _).trans hlip
      rw [hy] at h1 h2
      have ht_eq : t.1 = d - dist x (.vertex (Γ.graph.rayOrigin r)) := by linarith
      left
      rw [← ht_eq, Γ.graph.rayMap_coe_Ioi]

end MetricGraphSpheres

/-! ### 3. Tropical Chip-Firing Identities for Distance Spheres -/

section SphereIdentities

private lemma cfPoint_add_smul_cfPoint_eq (Γ : TropicalCurve.{u})
    {x y : Γ.graph.Point} {d ε δ : ℝ} (hxy : dist x y = d)
    (hε : 0 < ε) (hδ : 0 < δ) (hεdδ : ε ≤ d + δ) :
    cfPoint Γ x ε hε + (ofReal (-d) : TropicalSemifield) • cfPoint Γ y δ hδ =
      cfPoint Γ x ε hε := by
  apply Rat.ext_of_finite_eval
  intro z
  rw [Rat.eval_add_finite, Rat.eval_smul_ofReal, eval_cfPoint_finite, eval_cfPoint_finite,
    ← EReal.coe_add, max_eq_left]
  rw [EReal.coe_le_coe_iff]
  have htri : dist x z ≤ d + dist y z := by
    rw [← hxy]; exact dist_triangle x y z
  rcases le_total (dist y z) δ with h1 | h2
  · rw [min_eq_left h1]
    rcases le_total (dist x z) ε with hx1 | hx2
    · rw [min_eq_left hx1]; linarith
    · rw [min_eq_right hx2]; linarith
  · rw [min_eq_right h2]
    rcases le_total (dist x z) ε with hx1 | hx2
    · rw [min_eq_left hx1]; linarith
    · rw [min_eq_right hx2]; linarith

private lemma cfPoint_add_smul_cfPoint_inv_eq (Γ : TropicalCurve.{u})
    {x y : Γ.graph.Point} {d ε : ℝ} (hxy : dist x y = d)
    (hd : 0 < d) (hε : 0 < ε) (hdε : d < ε) :
    cfPoint Γ y d hd + (ofReal (-d) : TropicalSemifield) • (cfPoint Γ x ε hε)⁻¹ =
      (ofReal (-d) : TropicalSemifield) • (cfPoint Γ x ε hε)⁻¹ := by
  apply Rat.ext_of_finite_eval
  intro z
  rw [Rat.eval_add_finite, Rat.eval_smul_ofReal,
    Rat.eval_inv_finite _ _ (cfPoint_ne_zero Γ x ε hε),
    eval_cfPoint_finite, eval_cfPoint_finite, ← EReal.coe_neg, ← EReal.coe_add, max_eq_right]
  rw [EReal.coe_le_coe_iff]
  have htri : d ≤ dist x z + dist y z := by
    rw [← hxy, dist_comm y z]; exact dist_triangle x z y
  rcases le_total (dist x z) ε with hx1 | hx2
  · rw [min_eq_left hx1]
    rcases le_total (dist y z) d with hy1 | hy2
    · rw [min_eq_left hy1]; linarith
    · rw [min_eq_right hy2]; linarith [dist_nonneg (x := x) (y := z)]
  · rw [min_eq_right hx2]
    rcases le_total (dist y z) d with hy1 | hy2
    · rw [min_eq_left hy1]; linarith [dist_nonneg (x := y) (y := z)]
    · rw [min_eq_right hy2]; linarith

private lemma cfPoint_level_step_identity (Γ : TropicalCurve.{u})
    (x : Γ.graph.Point) {d ε : ℝ} (hd : 0 < d) (hdε : d < ε)
    (S : Finset Γ.graph.Point) (hS : ∀ y : Γ.graph.Point, dist x y = d ↔ y ∈ S) :
    ((cfPoint Γ x ε (hd.trans hdε))⁻¹ +
        algebraMap TropicalSemifield (Rat Γ) (ofReal d))⁻¹ =
      ((cfPoint Γ x ε (hd.trans hdε))⁻¹ ^ 2 +
          algebraMap TropicalSemifield (Rat Γ) (ofReal (2 * d)))⁻¹ *
        algebraMap TropicalSemifield (Rat Γ) (ofReal d) +
      ∑ y ∈ S, (ofReal (-d) : TropicalSemifield) •
        cfPoint Γ y (ε - d) (sub_pos.mpr hdε) := by
  classical
  have hε : 0 < ε := hd.trans hdε
  have hδ : 0 < ε - d := sub_pos.mpr hdε
  have hne_f : cfPoint Γ x ε hε ≠ 0 := cfPoint_ne_zero Γ x ε hε
  have hne_lhs : (cfPoint Γ x ε hε)⁻¹ +
      algebraMap TropicalSemifield (Rat Γ) (ofReal d) ≠ 0 := by
    intro h0
    have he := congrArg (fun f : Rat Γ ↦ f.eval (.finite x)) h0
    rw [Rat.eval_add_finite, Rat.eval_zero, Rat.eval_algebraMap_ofReal] at he
    rcases max_eq_bot.mp he with ⟨_, h2⟩; cases h2
  have hne_rhs1 : (cfPoint Γ x ε hε)⁻¹ ^ 2 +
      algebraMap TropicalSemifield (Rat Γ) (ofReal (2 * d)) ≠ 0 := by
    intro h0
    have he := congrArg (fun f : Rat Γ ↦ f.eval (.finite x)) h0
    rw [Rat.eval_add_finite, Rat.eval_zero, Rat.eval_algebraMap_ofReal] at he
    rcases max_eq_bot.mp he with ⟨_, h2⟩; cases h2
  have heval_sum : ∀ (T : Finset Γ.graph.Point) (z : Γ.ExtPoint),
      (∑ y ∈ T, (ofReal (-d) : TropicalSemifield) • cfPoint Γ y (ε - d) hδ).eval z =
        Finset.sup T (fun y ↦
          ((ofReal (-d) : TropicalSemifield) • cfPoint Γ y (ε - d) hδ).eval z) := by
    intro T z
    induction T using Finset.induction_on with
    | empty => simp [Rat.eval_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert, Rat.eval_add, ih]
  apply Rat.ext_of_finite_eval
  intro q
  rw [Rat.eval_inv_finite _ _ hne_lhs, Rat.eval_add_finite,
    Rat.eval_inv_finite _ _ hne_f, eval_cfPoint_finite,
    Rat.eval_algebraMap_ofReal, Rat.eval_add_finite, Rat.eval_mul_finite,
    Rat.eval_inv_finite _ _ hne_rhs1, Rat.eval_add_finite, sq,
    Rat.eval_mul_finite, Rat.eval_inv_finite _ _ hne_f, eval_cfPoint_finite,
    Rat.eval_algebraMap_ofReal, Rat.eval_algebraMap_ofReal, heval_sum]
  have hterm : ∀ y : Γ.graph.Point,
      ((ofReal (-d) : TropicalSemifield) • cfPoint Γ y (ε - d) hδ).eval (.finite q) =
        ((max (-d - dist y q) (-ε) : ℝ) : EReal) := by
    intro y
    rw [Rat.eval_smul_ofReal, eval_cfPoint_finite, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    rcases le_total (dist y q) (ε - d) with hm | hm
    · rw [min_eq_left hm, max_eq_left (by linarith)]; ring
    · rw [min_eq_right hm, max_eq_right (by linarith)]; ring
  simp_rw [hterm]
  have ereal_coe_max : ∀ a b : ℝ, max (a : EReal) (b : EReal) = ((max a b : ℝ) : EReal) := by
    intro a b; rcases le_total a b with h | h <;> simp [h, EReal.coe_le_coe_iff]
  have h1_coe : -max (- -min (dist x q) ε) d = min (max (-dist x q) (-ε)) (-d) := by
    rcases le_total (dist x q) d with hxd | hdx
    · rw [min_eq_left (hxd.trans hdε.le), neg_neg, max_eq_right hxd,
        max_eq_left (by linarith), min_eq_right (by linarith)]
    · rw [neg_neg, max_eq_left (le_min hdx hdε.le)]
      rcases le_total (dist x q) ε with hx1 | hx2
      · rw [min_eq_left hx1, max_eq_left (by linarith), min_eq_left (by linarith)]
      · rw [min_eq_right hx2, max_eq_right (by linarith), min_eq_left (by linarith)]
  have h2_coe : -max (- -min (dist x q) ε + - -min (dist x q) ε) (2 * d) + d =
      min (2 * max (-dist x q) (-ε) + d) (-d) := by
    rcases le_total (dist x q) d with hxd | hdx
    · rw [min_eq_left (hxd.trans hdε.le), neg_neg, max_eq_right (by linarith),
        max_eq_left (by linarith), min_eq_right (by linarith)]; ring
    · have h2d : 2 * d ≤ min (dist x q) ε + min (dist x q) ε := by
        have := le_min hdx hdε.le; linarith
      rw [neg_neg, max_eq_left h2d]
      rcases le_total (dist x q) ε with hx1 | hx2
      · rw [min_eq_left hx1, max_eq_left (by linarith), min_eq_left (by linarith)]; ring
      · rw [min_eq_right hx2, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
  rw [← EReal.coe_neg, ereal_coe_max, ← EReal.coe_neg, h1_coe,
    ← EReal.coe_add, ereal_coe_max, ← EReal.coe_neg, ← EReal.coe_add, h2_coe]
  rcases lt_trichotomy (dist x q) d with hlt | heq | hgt
  · have hlhs : min (max (-dist x q) (-ε)) (-d) = -d := by
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    have hrhs1 : min (2 * max (-dist x q) (-ε) + d) (-d) = -d := by
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    rw [hlhs, hrhs1, max_eq_left]
    refine Finset.sup_le fun y _ ↦ ?_
    exact EReal.coe_le_coe_iff.mpr (max_le (by linarith [dist_nonneg (x := y) (y := q)])
      (by linarith))
  · have hlhs : min (max (-dist x q) (-ε)) (-d) = -d := by
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    have hrhs1 : min (2 * max (-dist x q) (-ε) + d) (-d) = -d := by
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    rw [hlhs, hrhs1, max_eq_left]
    refine Finset.sup_le fun y _ ↦ ?_
    exact EReal.coe_le_coe_iff.mpr (max_le (by linarith [dist_nonneg (x := y) (y := q)])
      (by linarith))
  · rcases lt_or_ge (dist x q) ε with hltε | hgeε
    · have hlhs : min (max (-dist x q) (-ε)) (-d) = -dist x q := by
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      have hrhs1 : min (2 * max (-dist x q) (-ε) + d) (-d) = 2 * (-dist x q) + d := by
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      rw [hlhs, hrhs1]
      obtain ⟨y₀, hy₀_d, hy₀_q⟩ := Γ.exists_mid_dist_eq x q hd.le hgt.le
      have hy₀_mem : y₀ ∈ S := (hS y₀).mp hy₀_d
      have hsup_eq : Finset.sup S (fun y ↦ ((max (-d - dist y q) (-ε) : ℝ) : EReal)) =
          ((-dist x q : ℝ) : EReal) := by
        refine le_antisymm (Finset.sup_le fun y hy ↦ ?_) ?_
        · rw [EReal.coe_le_coe_iff]
          have htri : dist x q ≤ d + dist y q := by
            rw [← (hS y).mpr hy]; exact dist_triangle x y q
          exact max_le (by linarith) (by linarith)
        · refine le_trans ?_ (Finset.le_sup hy₀_mem)
          rw [EReal.coe_le_coe_iff, max_eq_left (by linarith)]
          linarith
      rw [hsup_eq, ereal_coe_max, max_eq_right (by linarith)]
    · have hlhs : min (max (-dist x q) (-ε)) (-d) = -ε := by
        rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      have hrhs1 : min (2 * max (-dist x q) (-ε) + d) (-d) = 2 * (-ε) + d := by
        rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      rw [hlhs, hrhs1]
      obtain ⟨y₀, hy₀_d, _⟩ := Γ.exists_mid_dist_eq x q hd.le hgt.le
      have hy₀_mem : y₀ ∈ S := (hS y₀).mp hy₀_d
      have hsup_eq : Finset.sup S (fun y ↦ ((max (-d - dist y q) (-ε) : ℝ) : EReal)) =
          ((-ε : ℝ) : EReal) := by
        refine le_antisymm (Finset.sup_le fun y hy ↦ ?_) ?_
        · rw [EReal.coe_le_coe_iff]
          have htri : dist x q ≤ d + dist y q := by
            rw [← (hS y).mpr hy]; exact dist_triangle x y q
          exact max_le (by linarith) le_rfl
        · refine le_trans ?_ (Finset.le_sup hy₀_mem)
          rw [EReal.coe_le_coe_iff]
          exact le_max_right _ _
      rw [hsup_eq, ereal_coe_max, max_eq_right (by linarith)]

end SphereIdentities

/-! ### 4. Sphere Fiber Level Sets -/

section SphereFibers

variable {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}

/-- Claim 3.12: For $x \in \Gamma_1 \setminus \Gamma_{1\infty}$, $\varepsilon > 0$
satisfying Claim 3.7, and $0 < d < \varepsilon$,
$\bigcup_{y \in \Gamma_1 : \mathrm{dist}(x, y) = d} \mathrm{Max}'_y \subset
\{ x' \in \Gamma_2 \mid \psi(\mathrm{CF}(\{x\}, \varepsilon))(x') = -d \}$. -/
theorem mem_maxPrimeFinite_sphere_subset
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (x : Γ₁.graph.Point) (ε : ℝ) (hε : 0 < ε)
    (hvalid : IsValidCfPointLevel ψ x ε hε)
    {d : ℝ} (hd0 : 0 < d) (hdε : d < ε) :
    (⋃ (y : Γ₁.graph.Point) (_ : dist x y = d), maxPrimeFinite ψ y) ⊆
      { x' : Γ₂.ExtPoint | (ψ (cfPoint Γ₁ x ε hε)).eval x' = ((-d : ℝ) : EReal) } := by
  rintro y' hy'
  simp only [Set.mem_iUnion] at hy'
  rcases hy' with ⟨y, hxy, hy'_mem⟩
  obtain ⟨δ, hδ, _⟩ := exists_cfPoint_affine_level ψ hψ y
  let ε₁ := min ε (d + δ / 2)
  have hdε₁ : d < ε₁ := lt_min hdε (by linarith)
  have hε₁ : 0 < ε₁ := hd0.trans hdε₁
  have hε₁_le : ε₁ ≤ ε := min_le_left _ _
  have hid1 := congrArg ψ
    (cfPoint_add_smul_cfPoint_eq Γ₁ hxy hε₁ hδ ((min_le_right ε (d + δ / 2)).trans (by linarith)))
  rw [map_add ψ, Algebra.smul_def, map_mul ψ, AlgHom.commutes ψ, ← Algebra.smul_def] at hid1
  have hev1 := congrArg (fun f : Rat Γ₂ ↦ f.eval y') hid1
  rw [Rat.eval_add, Rat.eval_smul_ofReal,
    (mem_maxPrimeFinite_iff_cfPoint ψ y δ hδ y').mpr hy'_mem, add_zero] at hev1
  have hge : ((-d : ℝ) : EReal) ≤ (ψ (cfPoint Γ₁ x ε₁ hε₁)).eval y' := by
    rw [← hev1]; exact le_max_right _ _
  have hid2 := congrArg ψ (cfPoint_add_smul_cfPoint_inv_eq Γ₁ hxy hd0 hε₁ hdε₁)
  rw [map_add ψ, Algebra.smul_def, map_mul ψ, AlgHom.commutes ψ, ← Algebra.smul_def,
    map_inv₀ ψ] at hid2
  have hev2 := congrArg (fun f : Rat Γ₂ ↦ f.eval y') hid2
  have hne_f1 : ψ (cfPoint Γ₁ x ε₁ hε₁) ≠ 0 := by
    intro h0
    exact cfPoint_ne_zero Γ₁ x ε₁ hε₁ (hψ (h0.trans (map_zero ψ).symm))
  rw [Rat.eval_add, (mem_maxPrimeFinite_iff_cfPoint ψ y d hd0 y').mpr hy'_mem,
    Rat.eval_smul_ofReal, Rat.eval_inv _ _ hne_f1] at hev2
  have hle : (ψ (cfPoint Γ₁ x ε₁ hε₁)).eval y' ≤ ((-d : ℝ) : EReal) := by
    cases hv : (ψ (cfPoint Γ₁ x ε₁ hε₁)).eval y' with
    | bot => exact bot_le
    | top =>
      have htop := (hvalid.mono hε₁ hε₁_le).1 y'
      rw [hv] at htop
      exact absurd htop.2 (by simp)
    | coe c =>
      rw [hv, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_zero, max_eq_right_iff,
        EReal.coe_le_coe_iff] at hev2
      rw [EReal.coe_le_coe_iff]; linarith
  have heq1 : (ψ (cfPoint Γ₁ x ε₁ hε₁)).eval y' = ((-d : ℝ) : EReal) := le_antisymm hle hge
  have hrel := congrArg ψ (cfPoint_eq_cfPointInf_add_ofReal Γ₁ x ε₁ hε₁)
  have hrel0 := congrArg ψ (cfPoint_eq_cfPointInf_add_ofReal Γ₁ x ε hε)
  rw [map_add ψ, AlgHom.commutes ψ] at hrel hrel0
  have he1 := congrArg (fun f : Rat Γ₂ ↦ f.eval y') hrel
  have he0 := congrArg (fun f : Rat Γ₂ ↦ f.eval y') hrel0
  rw [Rat.eval_add, Rat.eval_algebraMap_ofReal] at he1 he0
  rw [he1] at heq1
  have hinf_eq : (ψ (cfPointInf Γ₁ x)).eval y' = ((-d : ℝ) : EReal) := by
    rcases max_cases ((ψ (cfPointInf Γ₁ x)).eval y') ((-ε₁ : ℝ) : EReal) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rwa [hm] at heq1
    · rw [hm, EReal.coe_eq_coe_iff] at heq1; linarith
  rw [Set.mem_ofPred_eq, he0, hinf_eq, max_eq_left (EReal.coe_le_coe_iff.mpr (by linarith))]

/-- Lemma 3.20: For $x \in \Gamma_1 \setminus \Gamma_{1\infty}$, any
$\varepsilon > 0$ satisfying Claim 3.7, and any $0 < d < \varepsilon$,
$\{ x' \in \Gamma_2 \mid \psi(\mathrm{CF}(\{x\}, \varepsilon))(x') = -d \} \subset
\bigcup_{y \in \Gamma_1 : \mathrm{dist}(x, y) = d} \mathrm{Max}'_y$. -/
theorem sphere_subset_maxPrimeFinite_general
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (x : Γ₁.graph.Point) (ε : ℝ) (hε : 0 < ε)
    (hvalid : IsValidCfPointLevel ψ x ε hε)
    {d : ℝ} (hd0 : 0 < d) (hdε : d < ε) :
    { x' : Γ₂.ExtPoint | (ψ (cfPoint Γ₁ x ε hε)).eval x' = ((-d : ℝ) : EReal) } ⊆
      ⋃ (y : Γ₁.graph.Point) (_ : dist x y = d), maxPrimeFinite ψ y := by
  classical
  intro z' hz'
  rw [Set.mem_ofPred_eq] at hz'
  by_contra hnot
  have hloc : IsLocallyAffineNonzeroSlope (ψ (cfPoint Γ₁ x ε hε)) z' := by
    refine hvalid.2 z' ⟨?_, ?_⟩
    · rw [hz', EReal.coe_lt_coe_iff]; linarith
    · rw [hz', ← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith
  have hfin_z' : ∃ q' : Γ₂.graph.Point, z' = .finite q' := by
    rcases hloc with ⟨e, t₀, hq, _⟩ | ⟨r, t₀, hq, _⟩ <;> exact ⟨_, hq⟩
  rcases hfin_z' with ⟨q', rfl⟩
  let S : Finset Γ₁.graph.Point := (Γ₁.finite_sphere x (d := d)).toFinset
  have hS : ∀ y : Γ₁.graph.Point, dist x y = d ↔ y ∈ S := fun y ↦
    (Set.Finite.mem_toFinset (Γ₁.finite_sphere x (d := d))).symm
  let gapY : Γ₁.graph.Point → ℝ := fun y ↦
    match (ψ (cfPointInf Γ₁ y)).eval (.finite q') with
    | WithBot.some (WithTop.some c) => -c
    | _ => 1
  have hgapY_pos : ∀ y ∈ S, 0 < gapY y := by
    intro y hy
    have hy_not : (.finite q' : Γ₂.ExtPoint) ∉ maxPrimeFinite ψ y := fun hm ↦
      hnot (Set.mem_iUnion₂.mpr ⟨y, (hS y).mpr hy, hm⟩)
    have hle : (ψ (cfPointInf Γ₁ y)).eval (.finite q') ≤ 0 := by
      have hsup : sSup (Set.range (ψ (cfPointInf Γ₁ y)).eval) = 0 := by
        rw [sSup_eval_eq ψ hψ, sSup_eval_cfPointInf]
      rw [← hsup]
      exact le_csSup (OrderTop.bddAbove _)
        (Set.mem_range_self (TropicalCurve.ExtPoint.finite q'))
    have hlt0 : (ψ (cfPointInf Γ₁ y)).eval (.finite q') < 0 := lt_of_le_of_ne hle hy_not
    have hne0 : ψ (cfPointInf Γ₁ y) ≠ 0 := fun h0 ↦
      cfPointInf_ne_zero Γ₁ y (hψ (h0.trans (map_zero ψ).symm))
    rcases hg : ψ (cfPointInf Γ₁ y) with ⟨_ | g'⟩
    · exact absurd hg hne0
    · dsimp [gapY]
      rw [hg] at hlt0 ⊢
      have heval_g : (⟨some g'⟩ : Rat Γ₂).eval (.finite q') = ((g'.toFun q' : ℝ) : EReal) := rfl
      rw [heval_g] at hlt0 ⊢
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt0
      change -g'.toFun q' > 0
      linarith
  let δ : ℝ := if hS_ne : S.Nonempty then
      min (ε - d) ((S.inf' hS_ne gapY) / 2)
    else ε - d
  have hδ : 0 < δ := by
    dsimp [δ]; split_ifs with hS_ne
    · refine lt_min (sub_pos.mpr hdε) (half_pos ?_)
      rw [Finset.lt_inf'_iff]
      exact hgapY_pos
    · exact sub_pos.mpr hdε
  have hδ_le_sub : δ ≤ ε - d := by
    dsimp [δ]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  let ε₁ : ℝ := d + δ
  have hdε₁ : d < ε₁ := by dsimp [ε₁]; linarith
  have hε₁ : 0 < ε₁ := hd0.trans hdε₁
  have hε₁_le : ε₁ ≤ ε := by dsimp [ε₁]; linarith
  have hvalid₁ : IsValidCfPointLevel ψ x ε₁ hε₁ := hvalid.mono hε₁ hε₁_le
  have hz'₁ : (ψ (cfPoint Γ₁ x ε₁ hε₁)).eval (.finite q') = ((-d : ℝ) : EReal) := by
    have h1 := congrArg ψ (cfPoint_eq_cfPointInf_add_ofReal Γ₁ x ε₁ hε₁)
    have h2 := congrArg ψ (cfPoint_eq_cfPointInf_add_ofReal Γ₁ x ε hε)
    rw [map_add ψ, AlgHom.commutes ψ] at h1 h2
    have he1 := congrArg (fun f : Rat Γ₂ ↦ f.eval (.finite q')) h1
    have he2 := congrArg (fun f : Rat Γ₂ ↦ f.eval (.finite q')) h2
    rw [Rat.eval_add, Rat.eval_algebraMap_ofReal] at he1 he2
    rw [he2] at hz'
    have hinf_eq : (ψ (cfPointInf Γ₁ x)).eval (.finite q') = ((-d : ℝ) : EReal) := by
      rcases max_cases ((ψ (cfPointInf Γ₁ x)).eval (.finite q')) ((-ε : ℝ) : EReal) with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · rwa [hm] at hz'
      · rw [hm, EReal.coe_eq_coe_iff] at hz'; linarith
    rw [he1, hinf_eq, max_eq_left (EReal.coe_le_coe_iff.mpr (by linarith))]
  have hloc₁ : IsLocallyAffineNonzeroSlope (ψ (cfPoint Γ₁ x ε₁ hε₁)) (.finite q') := by
    refine hvalid₁.2 (.finite q') ⟨?_, ?_⟩
    · rw [hz'₁, EReal.coe_lt_coe_iff]; linarith
    · rw [hz'₁, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith
  have hy_val_z' : ∀ y ∈ S,
      (ψ (cfPoint Γ₁ y δ hδ)).eval (.finite q') = ((-δ : ℝ) : EReal) := by
    intro y hy
    have hrel := congrArg ψ (cfPoint_eq_cfPointInf_add_ofReal Γ₁ y δ hδ)
    rw [map_add ψ, AlgHom.commutes ψ] at hrel
    have he := congrArg (fun f : Rat Γ₂ ↦ f.eval (.finite q')) hrel
    rw [Rat.eval_add, Rat.eval_algebraMap_ofReal] at he
    rw [he, max_eq_right]
    have hne0 : ψ (cfPointInf Γ₁ y) ≠ 0 := fun h0 ↦
      cfPointInf_ne_zero Γ₁ y (hψ (h0.trans (map_zero ψ).symm))
    rcases hg : ψ (cfPointInf Γ₁ y) with ⟨_ | g'⟩
    · exact absurd hg hne0
    · have hS_ne : S.Nonempty := ⟨y, hy⟩
      have hinf_le : S.inf' hS_ne gapY ≤ gapY y := Finset.inf'_le gapY hy
      have hδ_le : δ ≤ (S.inf' hS_ne gapY) / 2 := by
        simp only [δ, hS_ne, ↓reduceDIte]; exact min_le_right _ _
      have hg_eq : gapY y = -g'.toFun q' := by
        dsimp [gapY]; rw [hg]; rfl
      have hgp := hgapY_pos y hy
      change ((g'.toFun q' : ℝ) : EReal) ≤ ((-δ : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff]
      linarith
  let U_open : Set Γ₂.graph.Point :=
    { w' : Γ₂.graph.Point |
        ((-d - δ / 2 : ℝ) : EReal) < (ψ (cfPoint Γ₁ x ε₁ hε₁)).eval (.finite w') } ∩
      ⋂ y ∈ S, { w' : Γ₂.graph.Point |
        (ψ (cfPointInf Γ₁ y)).eval (.finite w') < ((-δ : ℝ) : EReal) }
  have hU_open : IsOpen U_open := by
    refine IsOpen.inter ?_ (isOpen_biInter_finset fun y _ ↦ ?_)
    · exact isOpen_Ioi.preimage
        ((ψ (cfPoint Γ₁ x ε₁ hε₁)).continuous_eval.comp Γ₂.continuous_finitePoint)
    · exact isOpen_Iio.preimage
        ((ψ (cfPointInf Γ₁ y)).continuous_eval.comp Γ₂.continuous_finitePoint)
  have hq'_mem : q' ∈ U_open := by
    refine ⟨?_, Set.mem_iInter₂.mpr fun y hy ↦ ?_⟩
    · rw [Set.mem_ofPred_eq, hz'₁, EReal.coe_lt_coe_iff]; linarith
    · rw [Set.mem_ofPred_eq]
      have hne0 : ψ (cfPointInf Γ₁ y) ≠ 0 := fun h0 ↦
        cfPointInf_ne_zero Γ₁ y (hψ (h0.trans (map_zero ψ).symm))
      rcases hg : ψ (cfPointInf Γ₁ y) with ⟨_ | g'⟩
      · exact absurd hg hne0
      · have hS_ne : S.Nonempty := ⟨y, hy⟩
        have hinf_le : S.inf' hS_ne gapY ≤ gapY y := Finset.inf'_le gapY hy
        have hδ_le : δ ≤ (S.inf' hS_ne gapY) / 2 := by
          simp only [δ, hS_ne, ↓reduceDIte]; exact min_le_right _ _
        have hg_eq : gapY y = -g'.toFun q' := by
          dsimp [gapY]; rw [hg]; rfl
        have hgp := hgapY_pos y hy
        change ((g'.toFun q' : ℝ) : EReal) < ((-δ : ℝ) : EReal)
        rw [EReal.coe_lt_coe_iff]
        linarith
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hU_open q' hq'_mem
  obtain ⟨a, _, q₀, hq₀, hda, _, hfa, _⟩ := hloc₁.exists_strict_lt_and_gt hη
  have hq₀_eq : q₀ = q' := TropicalCurve.ExtPoint.finite.inj hq₀.symm
  subst hq₀_eq
  have ha_mem : a ∈ U_open := hball (by rw [Metric.mem_ball, dist_comm]; exact hda)
  have hfa_lt : (ψ (cfPoint Γ₁ x ε₁ hε₁)).eval (.finite a) < ((-d : ℝ) : EReal) := by
    rwa [hz'₁] at hfa
  have hfa_gt : ((-d - δ / 2 : ℝ) : EReal) < (ψ (cfPoint Γ₁ x ε₁ hε₁)).eval (.finite a) :=
    ha_mem.1
  have hy_a_eq : ∀ y ∈ S,
      (ψ (cfPoint Γ₁ y δ hδ)).eval (.finite a) = ((-δ : ℝ) : EReal) := by
    intro y hy
    have hrel := congrArg ψ (cfPoint_eq_cfPointInf_add_ofReal Γ₁ y δ hδ)
    rw [map_add ψ, AlgHom.commutes ψ] at hrel
    have he := congrArg (fun f : Rat Γ₂ ↦ f.eval (.finite a)) hrel
    rw [Rat.eval_add, Rat.eval_algebraMap_ofReal] at he
    have hlt := Set.mem_iInter₂.mp ha_mem.2 y hy
    rw [he, max_eq_right hlt.le]
  have hid := congrArg ψ (cfPoint_level_step_identity Γ₁ x hd0 hdε₁ S hS)
  have hε₁_sub : ε₁ - d = δ := by dsimp [ε₁]; ring
  simp only [hε₁_sub] at hid
  rw [map_add ψ, map_inv₀ ψ, map_add ψ, map_inv₀ ψ, AlgHom.commutes ψ,
    map_mul ψ, map_inv₀ ψ, map_add ψ, map_pow ψ, map_inv₀ ψ,
    AlgHom.commutes ψ, AlgHom.commutes ψ, map_sum ψ] at hid
  have hev := congrArg (fun f : Rat Γ₂ ↦ f.eval (.finite a)) hid
  have hne_f1 : ψ (cfPoint Γ₁ x ε₁ hε₁) ≠ 0 := fun h0 ↦
    cfPoint_ne_zero Γ₁ x ε₁ hε₁ (hψ (h0.trans (map_zero ψ).symm))
  have hne_lhs : (ψ (cfPoint Γ₁ x ε₁ hε₁))⁻¹ +
      algebraMap TropicalSemifield (Rat Γ₂) (ofReal d) ≠ 0 := by
    intro h0
    have he := congrArg (fun f : Rat Γ₂ ↦ f.eval (.finite a)) h0
    rw [Rat.eval_add_finite, Rat.eval_zero, Rat.eval_algebraMap_ofReal] at he
    rcases max_eq_bot.mp he with ⟨_, h2⟩; cases h2
  have hne_rhs1 : (ψ (cfPoint Γ₁ x ε₁ hε₁))⁻¹ ^ 2 +
      algebraMap TropicalSemifield (Rat Γ₂) (ofReal (2 * d)) ≠ 0 := by
    intro h0
    have he := congrArg (fun f : Rat Γ₂ ↦ f.eval (.finite a)) h0
    rw [Rat.eval_add_finite, Rat.eval_zero, Rat.eval_algebraMap_ofReal] at he
    rcases max_eq_bot.mp he with ⟨_, h2⟩; cases h2
  have hfa_real : ∃ c : ℝ, (ψ (cfPoint Γ₁ x ε₁ hε₁)).eval (.finite a) = ((c : ℝ) : EReal) := by
    rcases hfg : ψ (cfPoint Γ₁ x ε₁ hε₁) with ⟨_ | g'⟩
    · exact absurd hfg hne_f1
    · exact ⟨g'.toFun a, by rw [Rat.eval_some, NonzeroRat.eval_finite]⟩
  rcases hfa_real with ⟨c, hc⟩
  rw [hc, EReal.coe_lt_coe_iff] at hfa_lt hfa_gt
  have heval_sum : (∑ y ∈ S, ψ ((ofReal (-d) : TropicalSemifield) • cfPoint Γ₁ y δ hδ)).eval
      (.finite a) = Finset.sup S (fun _ ↦ ((-ε₁ : ℝ) : EReal)) := by
    have h1 : ∀ z : Γ₂.ExtPoint,
        (∑ y ∈ S, ψ ((ofReal (-d) : TropicalSemifield) • cfPoint Γ₁ y δ hδ)).eval z =
          Finset.sup S (fun y ↦
            (ψ ((ofReal (-d) : TropicalSemifield) • cfPoint Γ₁ y δ hδ)).eval z) := by
      intro z
      induction S using Finset.induction_on with
      | empty => simp [Rat.eval_zero]
      | @insert u s hu ih =>
        rw [Finset.sum_insert hu, Finset.sup_insert, Rat.eval_add, ih]
    rw [h1]
    refine Finset.sup_congr rfl fun y hy ↦ ?_
    rw [Algebra.smul_def, map_mul ψ, AlgHom.commutes ψ, ← Algebra.smul_def,
      Rat.eval_smul_ofReal, hy_a_eq y hy, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    dsimp [ε₁]; ring
  rw [Rat.eval_inv_finite _ _ hne_lhs, Rat.eval_add_finite,
    Rat.eval_inv_finite _ _ hne_f1, hc, Rat.eval_algebraMap_ofReal,
    Rat.eval_add_finite, Rat.eval_mul_finite, Rat.eval_inv_finite _ _ hne_rhs1,
    Rat.eval_add_finite, sq, Rat.eval_mul_finite, Rat.eval_inv_finite _ _ hne_f1, hc,
    Rat.eval_algebraMap_ofReal, Rat.eval_algebraMap_ofReal, heval_sum] at hev
  have hlhs_eq : -max (-((c : ℝ) : EReal)) ((d : ℝ) : EReal) = ((c : ℝ) : EReal) := by
    have h1 : max (-((c : ℝ) : EReal)) ((d : ℝ) : EReal) = ((-c : ℝ) : EReal) :=
      max_eq_left (EReal.coe_le_coe_iff.mpr (by linarith))
    rw [h1, ← EReal.coe_neg, neg_neg]
  have hrhs1_eq :
      -max (-((c : ℝ) : EReal) + -((c : ℝ) : EReal)) ((2 * d : ℝ) : EReal) + ((d : ℝ) : EReal) =
        ((2 * c + d : ℝ) : EReal) := by
    have h1 : max (-((c : ℝ) : EReal) + -((c : ℝ) : EReal)) ((2 * d : ℝ) : EReal) =
        ((-c + -c : ℝ) : EReal) :=
      max_eq_left (EReal.coe_le_coe_iff.mpr (by linarith))
    rw [h1, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  rw [hlhs_eq, hrhs1_eq] at hev
  have hsum_le : Finset.sup S (fun _ ↦ ((-ε₁ : ℝ) : EReal)) ≤ ((-ε₁ : ℝ) : EReal) :=
    Finset.sup_le fun _ _ ↦ le_rfl
  have hrhs_lt : ((2 * c + d : ℝ) : EReal) ⊔ Finset.sup S (fun _ ↦ ((-ε₁ : ℝ) : EReal)) <
      ((c : ℝ) : EReal) := by
    refine max_lt ?_ (hsum_le.trans_lt ?_)
    · rw [EReal.coe_lt_coe_iff]; linarith
    · rw [EReal.coe_lt_coe_iff]; dsimp [ε₁]; linarith
  have hev' : ((c : ℝ) : EReal) =
      ((2 * c + d : ℝ) : EReal) ⊔ Finset.sup S (fun _ ↦ ((-ε₁ : ℝ) : EReal)) := hev
  rw [hev'] at hrhs_lt
  exact lt_irrefl _ hrhs_lt

/-- Claim 3.13: For $x \in \Gamma_1 \setminus \Gamma_{1\infty}$, there exists
$\varepsilon > 0$ satisfying Claim 3.7 such that for any $0 < d < \varepsilon$,
$\{ x' \in \Gamma_2 \mid \psi(\mathrm{CF}(\{x\}, \varepsilon))(x') = -d \} \subset
\bigcup_{y \in \Gamma_1 : \mathrm{dist}(x, y) = d} \mathrm{Max}'_y$. -/
theorem sphere_subset_maxPrimeFinite
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (x : Γ₁.graph.Point) :
    ∃ ε > 0, ∃ hε : 0 < ε,
      IsValidCfPointLevel ψ x ε hε ∧
      ∀ {d : ℝ}, 0 < d → d < ε →
        { x' : Γ₂.ExtPoint | (ψ (cfPoint Γ₁ x ε hε)).eval x' = ((-d : ℝ) : EReal) } ⊆
          ⋃ (y : Γ₁.graph.Point) (_ : dist x y = d), maxPrimeFinite ψ y := by
  obtain ⟨ε, hε, hvalid⟩ := exists_cfPoint_affine_level ψ hψ x
  exact ⟨ε, hε, hε, ⟨fun x' ↦ (hvalid ε hε le_rfl).1 x', fun x' h ↦ (hvalid ε hε le_rfl).2 x' h⟩,
    fun hd0 hdε ↦ sphere_subset_maxPrimeFinite_general ψ hψ x ε hε
      ⟨fun x' ↦ (hvalid ε hε le_rfl).1 x', fun x' h ↦ (hvalid ε hε le_rfl).2 x' h⟩ hd0 hdε⟩

end SphereFibers

end Papers.arxiv_2304_03508
