module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Hyder, Quôc Anh Ngô, "On the Hang–Yang
   conjecture for GJMS equations on $${\mathbb {S}}^n$$", arXiv:2307.05401,
   https://arxiv.org/abs/2307.05401, DOI: https://doi.org/10.1007/s00208-023-02678-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05401.Compactness
public import Papers.arxiv_2307_05401.MovingPlanes

import PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrderRegularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Liouville Classification and Proof of the Main Theorem (Theorem 1.1)

This module combines the PDE-to-integral-equation equivalence (`IntegralEq`), uniform two-sided a
priori estimates (`Compactness`), the moving-plane hyperplane symmetry theorem (`MovingPlanes`),
and the spectral mean-free contraction estimate (`HigherOrderRegularity`) to prove Lemma 4.7
and Theorem 1.1 of Hyder–Ngô under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_05401.const_of_uNorth_symm_all_rotations`: geometric rigidity on `Sⁿ`
  (`n ≥ 3`): if every `O(n + 1)`-rotation of `v` has `{x₀ = 0}`-symmetric north-pole pullback
  `uNorth`, then `v` is constant.
* `Papers.arxiv_2307_05401.const_of_gjmsEq_small_alpha`: uniform small-exponent spectral
  contraction showing that for small `α ∈ (0, α₀]` and all `ε ∈ [0, 1 / 2]`, every positive smooth
  solution to `GjmsEq m n ε α` is constant.
* `Papers.arxiv_2307_05401.liouville_of_gjmsEq_zero`: Liouville theorem for the unperturbed
  subcritical case `ε = 0`, `0 < α < (n + 2m) / (2m - n)`.
* `Papers.arxiv_2307_05401.liouville_of_gjmsEq`: Lemma 4.7 / Theorem 1.1:
  for odd `n ≥ 3` and `2m > n`, there exists `ε_* ∈ (0, 1)` such that any
  positive smooth solution to `GjmsEq m n ε α` is constant whenever either `ε ∈ (0, ε_*)` and
  `0 < α ≤ (n + 2m) / (2m - n)`, or `ε = 0` and `0 < α < (n + 2m) / (2m - n)`.

## Source correspondence

`main.tex` (`arXiv:2307.05401`):
* Lemma 4.7 (lines 1317–1327):
  `Papers.arxiv_2307_05401.const_of_uNorth_symm_all_rotations`,
  `Papers.arxiv_2307_05401.liouville_of_gjmsEq`.
* Theorem 1.1 (lines 236–243):
  `Papers.arxiv_2307_05401.liouville_of_gjmsEq`,
  `Papers.arxiv_2307_05401.liouville_of_gjmsEq_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05401

open ConformalGeometry MeasureTheory Metric Module PaperLib Set TauCeti
open scoped ContDiff InnerProductSpace Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: Geometric Rigidity from Rotational Hyperplane Symmetry -/

/-- Geometric rigidity (Lemma 4.7): if `n ≥ 3` and `v : Sⁿ → ℝ` has the property
that for every orthogonal transformation `e ∈ O(n + 1)` the north-pole stereographic pullback
`uNorth m n (v ∘ e.unitSphereEquiv)` is symmetric across `{x₀ = 0}`, then `v` is constant. -/
theorem const_of_uNorth_symm_all_rotations {m n : ℕ} (hn : 3 ≤ n)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hsymm : ∀ e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      ∀ x : EuclideanSpace ℝ (Fin n),
        uNorth m n (v ∘ e.unitSphereEquiv) (reflectPlane n (by omega) 0 x) =
          uNorth m n (v ∘ e.unitSphereEquiv) x) :
    ∃ c : ℝ, ∀ p, v p = c := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hn1 : 1 ≤ n := by omega
  refine ⟨v (southPole n), fun p ↦ ?_⟩
  set q := southPole n
  by_cases hpq : p = q
  · rw [hpq]
  have hpq_val : (p : E) ≠ (q : E) := fun h ↦ hpq (Subtype.ext h)
  have hdiff_ne : (p : E) - (q : E) ≠ 0 := sub_ne_zero.mpr hpq_val
  have hdiff_pos : 0 < ‖(p : E) - (q : E)‖ := norm_pos_iff.mpr hdiff_ne
  let u₀ : E := ‖(p : E) - (q : E)‖⁻¹ • ((p : E) - (q : E))
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdiff_pos),
      inv_mul_cancel₀ hdiff_pos.ne']
  -- Find a unit vector `u_last` orthogonal to both `p` and `q` (possible since `n + 1 ≥ 4 > 2`).
  let S : Submodule ℝ E := Submodule.span ℝ ({(p : E), (q : E)} : Set E)
  have hS_le : finrank ℝ S ≤ 2 := by
    classical
    have h1 := finrank_span_le_card (R := ℝ) (M := E) ({(p : E), (q : E)} : Set E)
    have h2 : ({(p : E), (q : E)} : Set E).toFinset.card ≤ 2 := by
      have : ({(p : E), (q : E)} : Finset E).card ≤ 2 := Finset.card_le_two
      simpa using this
    exact h1.trans h2
  have hSorth_pos : 0 < finrank ℝ (Sᗮ : Submodule ℝ E) := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    have hE : finrank ℝ E = n + 1 := finrank_euclideanSpace_fin
    omega
  have hSorth_nontriv : Nontrivial (Sᗮ : Submodule ℝ E) :=
    Module.nontrivial_of_finrank_pos hSorth_pos
  obtain ⟨w, hw_ne⟩ := exists_ne (0 : (Sᗮ : Submodule ℝ E))
  have hw_val_ne : (w : E) ≠ 0 := fun h ↦ hw_ne (Subtype.ext h)
  have hw_pos : 0 < ‖(w : E)‖ := norm_pos_iff.mpr hw_val_ne
  let u_last : E := ‖(w : E)‖⁻¹ • (w : E)
  have hu_last_norm : ‖u_last‖ = 1 := by
    dsimp only [u_last]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  have hu_last_mem : u_last ∈ Sᗮ := Sᗮ.smul_mem _ w.2
  have hinner_p_last : ⟪u_last, (p : E)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal S u_last).mp hu_last_mem (p : E)
      (Submodule.subset_span (by simp))
  have hinner_q_last : ⟪u_last, (q : E)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal S u_last).mp hu_last_mem (q : E)
      (Submodule.subset_span (by simp))
  have hinner_u0_last : ⟪u₀, u_last⟫_ℝ = 0 := by
    dsimp only [u₀]
    rw [inner_smul_left, inner_sub_left, real_inner_comm u_last (p : E),
      real_inner_comm u_last (q : E), hinner_p_last, hinner_q_last, sub_self, mul_zero]
  -- Extend `{u₀, u_last}` at indices `⟨0, _⟩` and `Fin.last n` to an orthonormal basis `b`.
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let iL : Fin (n + 1) := Fin.last n
  have hi0_ne_iL : i0 ≠ iL := by
    intro h
    have := congrArg Fin.val h
    simp only [i0, iL, Fin.val_last] at this
    omega
  let s : Set (Fin (n + 1)) := {i0, iL}
  let vec : Fin (n + 1) → E := fun j ↦ if j = i0 then u₀ else u_last
  have hvec_orth : Orthonormal ℝ (s.domRestrict vec) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    rcases hj₁ with rfl | rfl <;> rcases hj₂ with rfl | rfl
    · simp [vec, hu₀_norm]
    · simp [vec, hi0_ne_iL, hi0_ne_iL.symm, hinner_u0_last]
    · simp only [vec, hi0_ne_iL.symm, ↓reduceIte]
      rw [real_inner_comm, hinner_u0_last]
    · simp [vec, hi0_ne_iL.symm, hu_last_norm]
  have hcard : finrank ℝ E = Fintype.card (Fin (n + 1)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hvec_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b i0 = u₀ := by
    have := hb i0 (by simp [s]); simpa [vec] using this
  have hbL : b iL = u_last := by
    have := hb iL (by simp [s]); simpa [vec, hi0_ne_iL.symm] using this
  let e : E ≃ₗᵢ[ℝ] E := b.repr.symm
  have he_symm_apply : ∀ y : E, ∀ j : Fin (n + 1), (e.symm y) j = ⟪b j, y⟫_ℝ := fun y j ↦ by
    change (b.repr y) j = ⟪b j, y⟫_ℝ
    exact b.repr_apply_apply y j
  -- Compute coordinates of `p' := e.symm p` and `q' := e.symm q`.
  let p' : sphere (0 : E) 1 := e.symm.unitSphereEquiv p
  let q' : sphere (0 : E) 1 := e.symm.unitSphereEquiv q
  have hp'_last : (p' : E) (Fin.last n) = 0 := by
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, he_symm_apply, hbL, hinner_p_last]
  have hq'_last : (q' : E) (Fin.last n) = 0 := by
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, he_symm_apply, hbL, hinner_q_last]
  have hp'_ne_north : p' ≠ northPole n := by
    intro h
    have hval := congrArg (fun z : sphere (0 : E) 1 ↦ (z : E) (Fin.last n)) h
    rw [hp'_last, coe_northPole, PiLp.single_apply] at hval
    simp at hval
  have hq'_zero : (q' : E) i0 = -((p' : E) i0) := by
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply, he_symm_apply, he_symm_apply, hb0]
    have hsum : ⟪u₀, (p : E)⟫_ℝ + ⟪u₀, (q : E)⟫_ℝ = 0 := by
      rw [← inner_add_right]
      dsimp only [u₀]
      rw [inner_smul_left, inner_sub_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (q : E) (p : E),
        mem_sphere_zero_iff_norm.mp p.2, mem_sphere_zero_iff_norm.mp q.2]
      ring
    linarith
  have hq'_ne : ∀ j : Fin (n + 1), j ≠ i0 → (q' : E) j = (p' : E) j := fun j hj ↦ by
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply, he_symm_apply, he_symm_apply]
    have horth : ⟪b j, u₀⟫_ℝ = 0 := by
      rw [← hb0]; exact b.orthonormal.2 hj
    have hdiff_orth : ⟪b j, (p : E) - (q : E)⟫_ℝ = 0 := by
      dsimp only [u₀] at horth
      rw [inner_smul_right] at horth
      exact (mul_eq_zero.mp horth).resolve_left (inv_ne_zero hdiff_pos.ne')
    rw [inner_sub_right] at hdiff_orth
    linarith
  -- Project `p'` via `stereoNorth` and show `stereoNorthInv (reflectPlane 0 x) = q'`.
  let x : EuclideanSpace ℝ (Fin n) := stereoNorth n p'
  have hx_inv : stereoNorthInv n x = p' := stereoNorthInv_stereoNorth hp'_ne_north
  have hx_apply : ∀ i : Fin n, x i = (p' : E) i.castSucc := fun i ↦ by
    dsimp only [x]
    rw [stereoNorth_apply, hp'_last, sub_zero, div_one]
  have hx_norm_sq : ‖x‖ ^ 2 = 1 := by
    have h1 : ‖(p' : E)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p'.2]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, hp'_last, norm_zero, zero_pow two_ne_zero,
      add_zero] at h1
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [hx_apply] using h1
  have hrefl_inv : stereoNorthInv n (reflectPlane n hn1 0 x) = q' := by
    apply Subtype.ext
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [stereoNorthInv_apply_last, norm_reflectPlane_zero hn1 x, hx_norm_sq, hq'_last]
      ring
    · rw [stereoNorthInv_apply_castSucc, norm_reflectPlane_zero hn1 x, hx_norm_sq]
      by_cases hi : i = ⟨0, hn1⟩
      · subst hi
        rw [reflectPlane_apply_zero, hx_apply]
        have heq_idx : (⟨0, hn1⟩ : Fin n).castSucc = i0 := rfl
        rw [heq_idx, hq'_zero]
        ring
      · rw [reflectPlane_apply_ne n hn1 0 x hi, hx_apply]
        have hne_idx : i.castSucc ≠ i0 := by
          intro h
          apply hi
          ext
          simpa [i0] using congrArg Fin.val h
        rw [hq'_ne i.castSucc hne_idx]
        ring
  -- Apply the `{x₀ = 0}` reflection symmetry of `uNorth m n (v ∘ e.unitSphereEquiv)`.
  have hsym := hsymm e x
  rw [uNorth_apply, uNorth_apply, Function.comp_apply, Function.comp_apply, hrefl_inv, hx_inv]
    at hsym
  have hcf_eq : stereoConformalFactor (reflectPlane n hn1 0 x) = stereoConformalFactor x := by
    rw [stereoConformalFactor_def, stereoConformalFactor_def, norm_reflectPlane_zero hn1 x]
  rw [hcf_eq] at hsym
  have hv_eq : v (e.unitSphereEquiv q') = v (e.unitSphereEquiv p') :=
    mul_left_cancel₀ (Real.rpow_pos_of_pos (stereoConformalFactor_pos x) _).ne' hsym
  have heq_p : e.unitSphereEquiv p' = p := Subtype.ext <| by
    dsimp only [p']
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply, e.apply_symm_apply]
  have heq_q : e.unitSphereEquiv q' = q := Subtype.ext <| by
    dsimp only [q']
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply, e.apply_symm_apply]
  rw [heq_q, heq_p] at hv_eq
  exact hv_eq.symm

/-! ### Section 2: Small-Exponent Spectral Contraction -/

/-- Uniform small-exponent Liouville theorem: for odd `3 ≤ n < 2m`, there exists `α₀ ∈ (0, 1 / 2]`
such that for all `ε ∈ [0, 1 / 2]` and all `α ∈ (0, α₀]`, every positive smooth solution to
`GjmsEq m n ε α` on `Sⁿ` is constant. -/
theorem const_of_gjmsEq_small_alpha {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hnm : n < 2 * m) :
    ∃ α₀ ∈ Set.Ioc (0 : ℝ) (1 / 2 : ℝ),
      ∀ {ε α : ℝ}, ε ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ) → α ∈ Set.Ioc (0 : ℝ) α₀ →
        ∀ {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ},
          ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v → (∀ p, 0 < v p) → GjmsEq m n ε α v →
          ∃ c : ℝ, ∀ p, v p = c := by
  have hhalf_lt : (1 / 2 : ℝ) < ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n) := by
    have hgap : (0 : ℝ) < (2 * m : ℝ) - n := by
      have : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hnm
      linarith
    rw [div_lt_div_iff₀ (by norm_num) hgap]
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    linarith
  obtain ⟨c₀, hc₀, hlb⟩ := exists_uniform_lower_bound_all_gjmsEq_nonneg (m := m) hodd hn hnm
    (εStar := 1 / 2) (αMax := 1 / 2) (by norm_num) hhalf_lt
  set K : ℝ := max 1 c₀⁻¹ ^ (3 / 2 : ℝ)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  set α₀ : ℝ := min (1 / 2 : ℝ) ((4 * K)⁻¹)
  have hα₀_pos : 0 < α₀ := lt_min (by norm_num) (inv_pos.mpr (by positivity))
  have hα₀_le_half : α₀ ≤ 1 / 2 := min_le_left _ _
  have hα₀_le_inv : α₀ ≤ (4 * K)⁻¹ := min_le_right _ _
  refine ⟨α₀, ⟨hα₀_pos, hα₀_le_half⟩, fun {ε α} hε hα {v} hv hv_pos hsol ↦ ?_⟩
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  have hσ_pos := TauCeti.roundSphereVolume_pos n
  have hα_half : α ∈ Set.Ioc (0 : ℝ) (1 / 2 : ℝ) := ⟨hα.1, hα.2.trans hα₀_le_half⟩
  have hv_lb : ∀ p, c₀ ≤ v p := hlb ε hε α hα_half v hv hv_pos hsol
  set vbar : ℝ := (∫ y, v y ∂σ) / TauCeti.roundSphereVolume n
  have hvbar_lb : c₀ ≤ vbar := by
    have h1 : ∫ y, (c₀ : ℝ) ∂σ ≤ ∫ y, v y ∂σ :=
      integral_mono (integrable_const c₀)
        (hv.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        hv_lb
    rw [integral_const, smul_eq_mul, TauCeti.Sobolev.toSphere_real_univ_eq_roundSphereVolume] at h1
    dsimp only [vbar]
    rw [le_div_iff₀ hσ_pos]
    linarith
  -- Lipschitz bound `|v(p)^{-α} - vbar^{-α}| ≤ (1 / 4) |v(p) - vbar|` via 1D MVT on `[c₀, ∞)`.
  have hlip : ∀ p, |(v p) ^ (-α) - vbar ^ (-α)| ≤ (1 / 4 : ℝ) * |v p - vbar| := fun p ↦ by
    have hderiv : ∀ x ∈ Set.Ici c₀,
        HasDerivWithinAt (fun t : ℝ ↦ t ^ (-α)) ((-α) * x ^ (-α - 1)) (Set.Ici c₀) x :=
      fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hc₀ hx).ne')).hasDerivWithinAt
    have hbound : ∀ x ∈ Set.Ici c₀, ‖(-α) * x ^ (-α - 1)‖ ≤ (1 / 4 : ℝ) := fun x hx ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le hc₀ hx
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hα.1,
        abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      have hpow_le : x ^ (-α - 1) ≤ K := by
        have hinv : x⁻¹ ≤ max 1 c₀⁻¹ := (inv_anti₀ hc₀ hx).trans (le_max_right _ _)
        calc x ^ (-α - 1) = (x⁻¹) ^ (α + 1) := by
              rw [Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le]
              congr 1; ring
          _ ≤ (max 1 c₀⁻¹) ^ (α + 1) :=
              Real.rpow_le_rpow (inv_nonneg.mpr hx_pos.le) hinv (by linarith [hα.1])
          _ ≤ (max 1 c₀⁻¹) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith [hα_half.2])
      calc α * x ^ (-α - 1) ≤ α₀ * K := mul_le_mul hα.2 hpow_le
            (Real.rpow_nonneg hx_pos.le _) hα₀_pos.le
        _ ≤ (4 * K)⁻¹ * K := mul_le_mul_of_nonneg_right hα₀_le_inv hK_pos.le
        _ = 1 / 4 := by field_simp [hK_pos.ne']
    have hmvt := (convex_Ici c₀).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      hvbar_lb (hv_lb p)
    simpa only [Real.norm_eq_abs] using hmvt
  -- Apply the mean-free spectral `L²` bound with `εStar = 1 / 2` (factor `(1 / (1 - 1 / 2))² = 4`).
  let g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ := fun p ↦ (v p) ^ (-α)
  have hg_cont : Continuous g :=
    hv.continuous.rpow_const fun p ↦ Or.inl (hv_pos p).ne'
  have heq : ∀ p, gjmsOperator m n v p -
      ε * ((((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n) * v p =
      ((((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n) * g p := fun p ↦ by
    have hp := (gjmsEq_iff.mp hsol) p
    dsimp only [g]
    linarith
  have hl2 := l2_sub_mean_le_of_gjms_shifted_eq (m := m) hodd (εStar := 1 / 2) (by norm_num)
    hε.1 hε.2 hv hg_cont heq (vbar ^ (-α))
  have hlip_sq : ∫ p, (g p - vbar ^ (-α)) ^ 2 ∂σ ≤
      (1 / 16 : ℝ) * ∫ p, (v p - vbar) ^ 2 ∂σ := by
    rw [← integral_const_mul]
    refine integral_mono
      (((hg_cont.sub continuous_const).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul
        ((hv.continuous.sub continuous_const).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun p ↦ ?_
    have h1 := hlip p
    have hsq : |g p - vbar ^ (-α)| ^ 2 ≤ ((1 / 4 : ℝ) * |v p - vbar|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, sq_abs] at hsq
    linarith
  have hI_nonneg : 0 ≤ ∫ p, (v p - vbar) ^ 2 ∂σ := integral_nonneg fun _ ↦ sq_nonneg _
  have hI_zero : ∫ p, (v p - vbar) ^ 2 ∂σ = 0 := by
    have h4 : (1 / (1 - (1 / 2 : ℝ))) ^ 2 = 4 := by norm_num
    rw [h4] at hl2
    linarith
  have hae : (fun p ↦ (v p - vbar) ^ 2) =ᵐ[σ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (((hv.continuous.sub continuous_const).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).mp hI_zero
  have hall : ∀ p, (v p - vbar) ^ 2 = 0 := fun p ↦
    congrFun
      (((hv.continuous.sub continuous_const).pow 2).ae_eq_iff_eq σ continuous_const |>.mp hae) p
  refine ⟨vbar, fun p ↦ ?_⟩
  have hsq0 : (v p - vbar) ^ 2 = 0 := hall p
  linarith [sq_eq_zero_iff.mp hsq0]

/-! ### Section 3: Proof of Theorem 1.1 and Lemma 4.7 -/

/-- Unperturbed subcritical Liouville theorem (Theorem 1.1, case 2): for odd `3 ≤ n < 2m`
and `α ∈ (0, (n + 2m) / (2m - n))`, every positive smooth solution to `GjmsEq m n 0 α` on `Sⁿ`
is constant. -/
theorem liouville_of_gjmsEq_zero {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hnm : n < 2 * m)
    {α : ℝ} (hα0 : 0 < α) (hα_lt : α < ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n))
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hv_pos : ∀ p, 0 < v p) (hsol : GjmsEq m n 0 α v) :
    ∃ c : ℝ, ∀ p, v p = c := by
  obtain ⟨C, hC, hbounds⟩ := exists_uniform_bounds_all_gjmsEq_nonneg (m := m) hodd hn hnm
    (εStar := 1 / 2) (αMax := α) (by norm_num) hα_lt
  obtain ⟨ε_star, hε_star, hsymm⟩ := movingPlane_symm_zero hodd hn hnm
    (γ := gammaConst m n) (εStar := 1 / 2) (C := C) (α₀ := α)
    (gammaConst_pos hodd hn hnm) (by norm_num) (by norm_num) hC hα0 hα_lt.le
  refine const_of_uNorth_symm_all_rotations (m := m) hn fun e x ↦ ?_
  have hv_rot : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (v ∘ e.unitSphereEquiv) :=
    hv.comp e.contMDiff_unitSphereEquiv
  have hv_rot_pos : ∀ p, 0 < (v ∘ e.unitSphereEquiv) p := fun p ↦ hv_pos _
  have hsol_rot : GjmsEq m n 0 α (v ∘ e.unitSphereEquiv) :=
    gjmsEq_comp_unitSphereEquiv e hv hsol
  have hbd_rot : ∀ p, C⁻¹ ≤ (v ∘ e.unitSphereEquiv) p ∧ (v ∘ e.unitSphereEquiv) p ≤ C :=
    hbounds 0 ⟨le_rfl, by norm_num⟩ α ⟨hα0, le_rfl⟩ _ hv_rot hv_rot_pos hsol_rot
  exact hsymm 0 ⟨le_rfl, hε_star.1⟩ α ⟨le_rfl, hα_lt.le⟩ (Or.inr hα_lt)
    (uNorth m n (v ∘ e.unitSphereEquiv)) (continuous_uNorth hv_rot.continuous)
    (isConformalBounded_uNorth_of_bounds hbd_rot)
    (gjmsEq_imp_integralEq_north hodd hn hnm 0 α hv_rot hv_rot_pos hsol_rot).2 x

/-- **Main Theorem (Theorem 1.1) and Lemma 4.7** of Hyder–Ngô:
for every odd integer `n ≥ 3` and every integer `m` with `2m > n`, there exists `ε_* ∈ (0, 1)`
such that under either:
1. `ε ∈ (0, ε_*)` and `0 < α ≤ (n + 2m) / (2m - n)`, or
2. `ε = 0` and `0 < α < (n + 2m) / (2m - n)`,
every positive smooth solution `v` on `Sⁿ` to `GjmsEq m n ε α` must be constant. -/
theorem liouville_of_gjmsEq {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hnm : n < 2 * m) :
    ∃ ε_star ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {ε α : ℝ} {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ},
        ((ε ∈ Set.Ioo 0 ε_star ∧ α ∈ Set.Ioc 0 (((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n))) ∨
          (ε = 0 ∧ α ∈ Set.Ioo 0 (((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)))) →
        ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v → (∀ p, 0 < v p) → GjmsEq m n ε α v →
        ∃ c : ℝ, ∀ p, v p = c := by
  obtain ⟨α₀, hα₀, hsmall⟩ := const_of_gjmsEq_small_alpha (m := m) hodd hn hnm
  have hα₀_le_crit : α₀ ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n) := by
    have hhalf : (1 / 2 : ℝ) < ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n) := by
      have hgap : (0 : ℝ) < (2 * m : ℝ) - n := by
        have : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hnm
        linarith
      rw [div_lt_div_iff₀ (by norm_num) hgap]
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      linarith
    exact hα₀.2.trans hhalf.le
  obtain ⟨C, hC, hbounds⟩ := exists_uniform_bounds_all_gjmsEq_pos (m := m) hodd hn hnm
    (εStar := 1 / 2) (by norm_num)
  obtain ⟨ε_star, hε_star, hsymm⟩ := movingPlane_symm_zero hodd hn hnm
    (γ := gammaConst m n) (εStar := 1 / 2) (C := C) (α₀ := α₀)
    (gammaConst_pos hodd hn hnm) (by norm_num) (by norm_num) hC hα₀.1 hα₀_le_crit
  refine ⟨ε_star, ⟨hε_star.1, by linarith [hε_star.2]⟩, fun {ε α v} hcase hv hv_pos hsol ↦ ?_⟩
  rcases hcase with ⟨hε, hα⟩ | ⟨rfl, hα⟩
  · by_cases hα_small : α ≤ α₀
    · exact hsmall ⟨hε.1.le, by linarith [hε.2, hε_star.2]⟩ ⟨hα.1, hα_small⟩ hv hv_pos hsol
    · push Not at hα_small
      refine const_of_uNorth_symm_all_rotations (m := m) hn fun e x ↦ ?_
      have hv_rot : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (v ∘ e.unitSphereEquiv) :=
        hv.comp e.contMDiff_unitSphereEquiv
      have hv_rot_pos : ∀ p, 0 < (v ∘ e.unitSphereEquiv) p := fun p ↦ hv_pos _
      have hsol_rot : GjmsEq m n ε α (v ∘ e.unitSphereEquiv) :=
        gjmsEq_comp_unitSphereEquiv e hv hsol
      have hbd_rot : ∀ p, C⁻¹ ≤ (v ∘ e.unitSphereEquiv) p ∧ (v ∘ e.unitSphereEquiv) p ≤ C :=
        hbounds ε ⟨hε.1, by linarith [hε.2, hε_star.2]⟩ α hα _ hv_rot hv_rot_pos hsol_rot
      exact hsymm ε ⟨hε.1.le, hε.2⟩ α ⟨hα_small.le, hα.2⟩ (Or.inl hε.1)
        (uNorth m n (v ∘ e.unitSphereEquiv)) (continuous_uNorth hv_rot.continuous)
        (isConformalBounded_uNorth_of_bounds hbd_rot)
        (gjmsEq_imp_integralEq_north hodd hn hnm ε α hv_rot hv_rot_pos hsol_rot).2 x
  · exact liouville_of_gjmsEq_zero hodd hn hnm hα.1 hα.2 hv hv_pos hsol

end Papers.arxiv_2307_05401

end
