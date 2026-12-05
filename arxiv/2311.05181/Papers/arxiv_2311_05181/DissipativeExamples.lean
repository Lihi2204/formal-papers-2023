module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Dykhovychnyi, Alexander
   Panchenko, "Energy-efficient flocking with nonlinear navigational feedback",
   arXiv:2311.05181, https://arxiv.org/abs/2311.05181, DOI:
   https://doi.org/10.1007/s11071-024-10527-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05181.Dissipative

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dissipative Dynamics: Non-Vacuity Witnesses and Boundary Sharpness

Constructs explicit, non-degenerate two-agent planar (`N = 2`, `d = 2`) witnesses and sharpness
examples for Section 3 of Dykhovychnyi and Panchenko (`arXiv:2311.05181`)
under standard Lean axioms:

- `exists_properExactFlocking_witness`: non-vacuity witness for Theorem 1
  (`exhibitsProperExactFlocking_of_zero_leader_acc`) with `v_0 = 0`,
  `α, β > 0`, continuous generating functions `h`, `g`, and non-constant laboratory-frame velocity
  matching `V 0 0 ≠ V 0 1` and `V 0 0 ≠ vl 0`.
- `counterexample_attractor_proximityGraph_boundary`: boundary sharpness counterexample showing
  that the attractor velocity consensus claim fails for the closed
  proximity graph (`‖X_i - X_j‖ ≤ r_D`) because `w_D(r_D) = 0`, motivating `strictProximityGraph`.
- `exists_braking_leader_energy_growth_witness`: non-vacuity witness for the braking-leader energy
  growth mechanism (`energy_deriv_pos_of_braking_leader`, Remark 2 in `\label{section:diss}`).
-/

namespace Papers.arxiv_2311_05181

open Filter Topology

public section

/-! ### 1. Shared planar helpers, cubic Hermite bumps, and `C^1` cut-off profiles -/

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private noncomputable def vec2 (a b : ℝ) : AgentVec 2 :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1

private lemma norm_sq_vec2 (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [vec2]

private lemma norm_vec2_zero_snd (a : ℝ) : ‖vec2 a 0‖ = |a| := by
  have hsq : ‖vec2 a 0‖ ^ 2 = |a| ^ 2 := by
    rw [norm_sq_vec2, sq_abs]
    ring
  nlinarith [norm_nonneg (vec2 a 0), abs_nonneg a]

private lemma hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun τ ↦ vec2 (f τ) (g τ)) (vec2 f' g') t :=
  (hf.smul_const (EuclideanSpace.single 0 (1 : ℝ))).fun_add
    (hg.smul_const (EuclideanSpace.single 1 (1 : ℝ)))

private noncomputable def hermiteBump (r s : ℝ) : ℝ :=
  if s ≤ 0 then 1 else if r ≤ s then 0 else 1 - 3 * (s / r) ^ 2 + 2 * (s / r) ^ 3

private lemma hermiteBump_spec {r : ℝ} (hr : 0 < r) :
    (∀ s, 0 ≤ hermiteBump r s) ∧ (∀ s, hermiteBump r s ≤ 1) ∧
    AntitoneOn (hermiteBump r) (Set.Ici 0) ∧ ContDiff ℝ 1 (hermiteBump r) ∧
    (∀ s ≥ r, hermiteBump r s = 0) ∧ (∀ s, 0 ≤ s → s < r → 0 < hermiteBump r s) := by
  let p : ℝ → ℝ := fun s ↦ 1 - 3 * (s / r) ^ 2 + 2 * (s / r) ^ 3
  let q : ℝ → ℝ := fun s ↦ (6 / r ^ 3) * max 0 (min s r) * (max 0 (min s r) - r)
  have hp_d : ∀ s, HasDerivAt p ((6 / r ^ 3) * s * (s - r)) s := fun s ↦ by
    have hid : HasDerivAt (fun x : ℝ ↦ x / r) (1 / r) s := (hasDerivAt_id' s).div_const r
    have h2 : HasDerivAt (fun x : ℝ ↦ 3 * (x / r) ^ 2) (3 * (2 * (s / r) ^ 1 * (1 / r))) s :=
      (hid.fun_pow 2).const_mul (3 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ ↦ 2 * (x / r) ^ 3) (2 * (3 * (s / r) ^ 2 * (1 / r))) s :=
      (hid.fun_pow 3).const_mul (2 : ℝ)
    refine (((hasDerivAt_const s (1 : ℝ)).fun_sub h2).fun_add h3).congr_deriv ?_
    field_simp [hr.ne']
    ring
  have hd_all : ∀ s, HasDerivAt (hermiteBump r) (q s) s := fun s ↦ by
    rcases lt_trichotomy s 0 with hs0 | rfl | hs_pos
    · rw [show q s = 0 by simp [q, max_eq_left (le_trans (min_le_left s r) hs0.le)]]
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hs0) fun u (hu : u < 0) ↦ by
          simp [hermiteBump, hu.le])
    · rw [show q 0 = 0 by simp [q], ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
      refine HasDerivWithinAt.union
        (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt).congr
          (fun u (hu : u ≤ 0) ↦ by simp [hermiteBump, hu]) (by simp [hermiteBump])) ?_
      have hp0 : HasDerivWithinAt p 0 (Set.Ici 0) 0 := by
        simpa using (hp_d 0).hasDerivWithinAt (s := Set.Ici 0)
      refine hp0.congr_of_eventuallyEq ?_ (by simp [hermiteBump, p])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr), self_mem_nhdsWithin] with
        u (hur : u < r) (hu0 : 0 ≤ u)
      rcases eq_or_lt_of_le hu0 with rfl | hpos <;> simp [hermiteBump, p, *, not_le.mpr]
    · rcases lt_trichotomy s r with hsr | hsr | hs_gtr
      · rw [show q s = (6 / r ^ 3) * s * (s - r) by
          simp [q, min_eq_left hsr.le, max_eq_right hs_pos.le]]
        refine (hp_d s).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hs_pos hsr] with u ⟨hu0, hur⟩
        simp [hermiteBump, p, not_le.mpr hu0, not_le.mpr hur]
      · subst s
        rw [show q r = 0 by simp [q, max_eq_right hr.le],
          ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := r)]
        refine HasDerivWithinAt.union ?_
          (((hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt).congr
            (fun u (hu : r ≤ u) ↦ by simp [hermiteBump, not_le.mpr (lt_of_lt_of_le hr hu), hu])
            (by simp [hermiteBump, not_le.mpr hr]))
        have hpr : HasDerivWithinAt p 0 (Set.Iic r) r := by
          simpa using (hp_d r).hasDerivWithinAt (s := Set.Iic r)
        have hpr_val : p r = 0 := by
          simp only [p, div_self hr.ne']
          ring
        refine hpr.congr_of_eventuallyEq ?_ (by simp [hermiteBump, not_le.mpr hr, hpr_val])
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr), self_mem_nhdsWithin] with
          u (hu0 : 0 < u) (hur : u ≤ r)
        rcases eq_or_lt_of_le hur with rfl | hltr
        · simp [hermiteBump, not_le.mpr hr, hpr_val]
        · simp [hermiteBump, p, not_le.mpr hu0, not_le.mpr hltr]
      · have hm : max 0 (min s r) = r := by simp [min_eq_right hs_gtr.le, hr.le]
        rw [show q s = 0 by simp [q, hm]]
        refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hs_gtr] with u (hur : r < u)
        simp [hermiteBump, not_le.mpr (lt_trans hr hur), hur.le]
  have hdiff : Differentiable ℝ (hermiteBump r) := fun s ↦ (hd_all s).differentiableAt
  have hderiv_eq : deriv (hermiteBump r) = q := funext fun s ↦ (hd_all s).deriv
  have hm_cont : Continuous fun s : ℝ ↦ max 0 (min s r) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hq_cont : Continuous q := (continuous_const.mul hm_cont).mul (hm_cont.sub continuous_const)
  have hq_nonpos : ∀ s, deriv (hermiteBump r) s ≤ 0 := fun s ↦ by
    rw [hderiv_eq]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity) (le_max_left 0 _))
      (sub_nonpos.mpr (max_le hr.le (min_le_right s r)))
  refine ⟨fun s ↦ ?_, fun s ↦ ?_,
    (antitone_of_deriv_nonpos hdiff hq_nonpos).antitoneOn (Set.Ici 0),
    contDiff_one_iff_deriv.mpr ⟨hdiff, hderiv_eq ▸ hq_cont⟩,
    fun s hs ↦ by simp [hermiteBump, not_le.mpr (lt_of_lt_of_le hr hs), hs], fun s hs0 hsr ↦ ?_⟩
  · dsimp only [hermiteBump]
    split_ifs with h1 h2
    · exact zero_le_one
    · exact le_rfl
    · push Not at h1 h2
      have hu0 : 0 ≤ s / r := div_nonneg h1.le hr.le
      rw [show 1 - 3 * (s / r) ^ 2 + 2 * (s / r) ^ 3 =
        (1 - s / r) ^ 2 * (1 + 2 * (s / r)) by ring]
      exact mul_nonneg (sq_nonneg _) (by linarith)
  · dsimp only [hermiteBump]
    split_ifs with h1 h2
    · exact le_rfl
    · exact zero_le_one
    · push Not at h1 h2
      have hu1 : s / r < 1 := (div_lt_one hr).mpr h2
      have hnn : 0 ≤ (s / r) ^ 2 * (3 - 2 * (s / r)) := mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith [show 1 - (1 - 3 * (s / r) ^ 2 + 2 * (s / r) ^ 3) =
        (s / r) ^ 2 * (3 - 2 * (s / r)) by ring]
  · rcases eq_or_lt_of_le hs0 with rfl | hpos
    · simp [hermiteBump]
    · simp only [hermiteBump, not_le.mpr hpos, not_le.mpr hsr, ite_false]
      have hu0 : 0 < s / r := div_pos hpos hr
      have hu1 : s / r < 1 := (div_lt_one hr).mpr hsr
      rw [show 1 - 3 * (s / r) ^ 2 + 2 * (s / r) ^ 3 =
        (1 - s / r) ^ 2 * (1 + 2 * (s / r)) by ring]
      exact mul_pos (sq_pos_of_pos (by linarith)) (by linarith)

private lemma contDiff_one_quadCutoff {c a : ℝ} (ha : 0 < a) :
    ContDiff ℝ 1 (fun s : ℝ ↦ if s ≤ a then 0 else c * ((s - a) ^ 2 / s)) := by
  let f : ℝ → ℝ := fun s ↦ if s ≤ a then 0 else c * ((s - a) ^ 2 / s)
  let q : ℝ → ℝ := fun s ↦ c * (1 - a ^ 2 / (max a s) ^ 2)
  have hrat : ∀ u : ℝ, u ≠ 0 →
      HasDerivAt (fun x : ℝ ↦ c * ((x - a) ^ 2 / x)) (c * (1 - a ^ 2 / u ^ 2)) u :=
    fun u hu ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x - a) ^ 2) (2 * (u - a)) u := by
        convert ((hasDerivAt_id' u).sub_const a).fun_pow 2 using 1
        ring
      refine ((h1.fun_div (hasDerivAt_id' u) hu).const_mul c).congr_deriv ?_
      field_simp [hu]
      ring
  have hd_all : ∀ s : ℝ, HasDerivAt f (q s) s := fun s ↦ by
    rcases lt_trichotomy s a with hsa | hsa | hs_gta
    · rw [show q s = 0 by simp [q, max_eq_left hsa.le, div_self (pow_ne_zero 2 ha.ne')]]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hsa] with u (hu : u < a)
      simp [f, hu.le]
    · subst s
      rw [show q a = 0 by simp [q, div_self (pow_ne_zero 2 ha.ne')],
        ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := a)]
      refine HasDerivWithinAt.union
        (((hasDerivAt_const a (0 : ℝ)).hasDerivWithinAt).congr
          (fun u (hu : u ≤ a) ↦ by simp [f, hu]) (by simp [f])) ?_
      have hra : HasDerivWithinAt (fun x : ℝ ↦ c * ((x - a) ^ 2 / x)) 0 (Set.Ici a) a := by
        simpa [div_self (pow_ne_zero 2 ha.ne')] using
          (hrat a ha.ne').hasDerivWithinAt (s := Set.Ici a)
      refine hra.congr (fun u (hu : a ≤ u) ↦ ?_) (by simp [f])
      rcases eq_or_lt_of_le hu with rfl | hgt
      · simp [f]
      · simp [f, not_le.mpr hgt]
    · rw [show q s = c * (1 - a ^ 2 / s ^ 2) by simp [q, max_eq_right hs_gta.le]]
      refine (hrat s (lt_trans ha hs_gta).ne').congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs_gta] with u (hu : a < u)
      simp [f, not_le.mpr hu]
  refine contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hd_all s).differentiableAt, ?_⟩
  rw [show deriv f = q from funext fun s ↦ (hd_all s).deriv]
  refine continuous_const.mul (continuous_const.sub (continuous_const.div
    ((continuous_const.max continuous_id).pow 2) fun s ↦ ?_))
  have hge : a ≤ max a s := le_max_left a s
  exact pow_ne_zero 2 (lt_of_lt_of_le ha hge).ne'

/-! ### 2. Non-vacuity witness for Theorem 1 -/

/-- Non-vacuity witness for Theorem 1 (`exhibitsProperExactFlocking_of_zero_leader_acc`):
explicit `N = 2`, `d = 2` system with `α > 0`, `β > 0`, `v_0 = 0`,
continuous generating functions, zero leader acceleration, non-constant separated agent
trajectories satisfying `V 0 0 ≠ V 0 1` and `V 0 0 ≠ vl 0`, and proper exact flocking. -/
theorem exists_properExactFlocking_witness :
    ∃ (P : FlockingParams) (ql vl : ℝ → AgentVec 2) (Q V : ℝ → AgentConfig 2 2),
      0 < P.α ∧ 0 < P.β ∧ P.v0 = 0 ∧ Continuous (hGen P) ∧ Continuous (gGen P) ∧
      IsVirtualLeader ql vl (fun _ ↦ 0) ∧ IsModelSolution P ql vl Q V ∧
      V 0 0 ≠ V 0 1 ∧ V 0 0 ≠ vl 0 ∧ ExhibitsProperExactFlocking ql vl Q V := by
  obtain ⟨hw_nn, hw_le1, hw_anti, hw_c1, hw_supp, _⟩ := hermiteBump_spec zero_lt_one
  let P : FlockingParams :=
    { M := 1, hM := zero_lt_one, A := 1, hA := zero_lt_one, rC := 1, hrC := zero_lt_one,
      wC := hermiteBump 1, hwC_nonneg := fun s _ ↦ hw_nn s,
      hwC_le_one := fun s _ ↦ hw_le1 s, hwC_anti := hw_anti,
      hwC_c1 := hw_c1, hwC_supp := hw_supp, B := 1, hB := zero_lt_one, rD := 1, hrD := zero_lt_one,
      wD := hermiteBump 1, hwD_nonneg := fun s _ ↦ hw_nn s,
      hwD_le_one := fun s _ ↦ hw_le1 s, hwD_anti := hw_anti,
      hwD_c1 := hw_c1, hwD_supp := hw_supp, α := 1, hα := zero_le_one, r0 := 5,
      hr0 := by norm_num, k := fun s ↦ (s - 5) ^ 2,
      hk_pos := fun _ hs ↦ sq_pos_of_pos (sub_pos.mpr hs),
      hk_mono := fun s₁ hs₁ _ _ h12 ↦ by
        have h1 : 0 < s₁ - 5 := sub_pos.mpr hs₁
        nlinarith,
      β := 1, hβ := zero_le_one, v0 := 0, hv0 := le_rfl,
      p := fun s ↦ s ^ (3 / 2 : ℝ),
      hp_pos := fun _ hs ↦ Real.rpow_pos_of_pos hs _,
      hp_mono := fun _ hs₁ _ _ h12 ↦ Real.rpow_lt_rpow (le_of_lt hs₁) h12 (by norm_num) }
  have hh_cont : Continuous (hGen P) := by
    have heq : hGen P = fun s ↦ if s ≤ 5 then 0 else (1 : ℝ) * ((s - 5) ^ 2 / s) := by
      ext s; rw [hGen_def]
    rw [heq]
    exact (contDiff_one_quadCutoff (c := 1) (a := 5) (by norm_num)).continuous
  have hg_eq : gGen P = Real.sqrt := by
    ext s
    rw [gGen_def]
    change (if s ≤ 0 then 0 else 1 * (s ^ (3 / 2 : ℝ) / s)) = Real.sqrt s
    split_ifs with hs
    · exact (Real.sqrt_eq_zero_of_nonpos hs).symm
    · push Not at hs
      rw [one_mul, Real.sqrt_eq_rpow]
      calc s ^ (3 / 2 : ℝ) / s
          = s ^ (3 / 2 : ℝ) / s ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ ((3 / 2 : ℝ) - 1) := (Real.rpow_sub hs _ _).symm
        _ = s ^ (1 / 2 : ℝ) := by norm_num
  have hg_cont : Continuous (gGen P) := by
    rw [hg_eq]
    exact Real.continuous_sqrt
  let ql : ℝ → AgentVec 2 := fun _ ↦ 0
  let vl : ℝ → AgentVec 2 := fun _ ↦ 0
  let q : ℝ → ℝ := fun t ↦ 3 - 2 / (1 + t / 2)
  let v : ℝ → ℝ := fun t ↦ ((1 + t / 2) ^ 2)⁻¹
  let Q : ℝ → AgentConfig 2 2 := fun t i ↦ if i = 0 then vec2 (q t) 0 else vec2 (-q t) 0
  let V : ℝ → AgentConfig 2 2 := fun t i ↦ if i = 0 then vec2 (v t) 0 else vec2 (-v t) 0
  have hL : IsVirtualLeader ql vl (fun _ ↦ 0) := by
    rw [isVirtualLeader_iff]
    exact ⟨contDiff_const, fun t _ ↦ ⟨hasDerivAt_const t 0, hasDerivAt_const t 0⟩⟩
  have hq_deriv : ∀ t ≥ 0, HasDerivAt q (v t) t := fun t ht ↦ by
    have hden : 1 + t / 2 ≠ 0 := by linarith
    have hl : HasDerivAt (fun τ : ℝ ↦ 1 + τ / 2) (1 / 2 : ℝ) t := by
      simpa using ((hasDerivAt_id' t).div_const (2 : ℝ)).const_add (1 : ℝ)
    refine ((hasDerivAt_const t (3 : ℝ)).fun_sub
      ((hasDerivAt_const t (2 : ℝ)).fun_div hl hden)).congr_deriv ?_
    dsimp only [v]
    field_simp [hden]
    ring
  have hv_deriv : ∀ t ≥ 0, HasDerivAt v (-((1 + t / 2) ^ 3)⁻¹) t := fun t ht ↦ by
    have hden : 1 + t / 2 ≠ 0 := by linarith
    have hl : HasDerivAt (fun τ : ℝ ↦ 1 + τ / 2) (1 / 2 : ℝ) t := by
      simpa using ((hasDerivAt_id' t).div_const (2 : ℝ)).const_add (1 : ℝ)
    have hsq : HasDerivAt (fun τ : ℝ ↦ (1 + τ / 2) ^ 2) (1 + t / 2) t := by
      refine (hl.fun_pow 2).congr_deriv ?_
      ring
    refine (hsq.fun_inv (pow_ne_zero 2 hden)).congr_deriv ?_
    field_simp [hden]
  have hsol : IsModelSolution P ql vl Q V := by
    rw [isModelSolution_iff]
    intro t ht i
    have hden_pos : 1 ≤ 1 + t / 2 := by linarith
    have hdiv_pos : 0 < 2 / (1 + t / 2) := div_pos zero_lt_two (by linarith)
    have hdiv_le : 2 / (1 + t / 2) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hq_ge1 : 1 ≤ q t := by dsimp only [q]; linarith
    have hq_le5 : q t ≤ 5 := by dsimp only [q]; linarith
    have hdist01 : ‖Q t 0 - Q t 1‖ = 2 * q t := by
      have hsub : Q t 0 - Q t 1 = vec2 (2 * q t) 0 := by
        simp only [Q, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, vec2]
        module
      rw [hsub, norm_vec2_zero_snd, abs_of_nonneg (by linarith)]
    have hC0 : ∀ j : Fin 2, conservativeForce P (Q t) j = 0 := fun j ↦ by
      rw [conservativeForce_eq_sum_univ, Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [pairConservativeForce_self, zero_add, pairConservativeForce_def, hdist01,
          P.hwC_supp _ (show P.rC ≤ 2 * q t by change (1 : ℝ) ≤ 2 * q t; linarith),
          mul_zero, zero_smul]
      · rw [pairConservativeForce_self, add_zero, pairConservativeForce_def, norm_sub_rev,
          hdist01, P.hwC_supp _ (show P.rC ≤ 2 * q t by change (1 : ℝ) ≤ 2 * q t; linarith),
          mul_zero, zero_smul]
    have hD0 : ∀ j : Fin 2, dissipativeForce P (Q t) (V t) j = 0 := fun j ↦ by
      rw [dissipativeForce_eq_sum_univ, Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [pairDissipativeForce_self, zero_add, pairDissipativeForce_def, hdist01,
          P.hwD_supp _ (show P.rD ≤ 2 * q t by change (1 : ℝ) ≤ 2 * q t; linarith),
          mul_zero, neg_zero, zero_smul]
      · rw [pairDissipativeForce_self, add_zero, pairDissipativeForce_def, norm_sub_rev,
          hdist01, P.hwD_supp _ (show P.rD ≤ 2 * q t by change (1 : ℝ) ≤ 2 * q t; linarith),
          mul_zero, neg_zero, zero_smul]
    have hv_pos : 0 < v t := inv_pos.mpr (pow_pos (by linarith) 2)
    have hsqrt_v : Real.sqrt (v t) = (1 + t / 2)⁻¹ := by
      dsimp only [v]
      rw [Real.sqrt_inv, Real.sqrt_sq (by linarith)]
    have hnormQ : ‖Q t i - ql t‖ ≤ P.r0 := by
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp only [Q, ql, ↓reduceIte, sub_zero, norm_vec2_zero_snd,
          abs_of_nonneg (by linarith : 0 ≤ q t)]
        exact hq_le5
      · simp only [Q, ql, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, sub_zero,
          norm_vec2_zero_snd, abs_neg, abs_of_nonneg (by linarith : 0 ≤ q t)]
        exact hq_le5
    have hP0 : posAlignmentForce P (Q t i - ql t) = 0 := posAlignmentForce_of_norm_le P hnormQ
    have hnormV : ‖V t i - vl t‖ = v t := by
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp [V, vl, norm_vec2_zero_snd, abs_of_nonneg hv_pos.le]
      · simp [V, vl, norm_vec2_zero_snd, abs_of_nonneg hv_pos.le]
    have hVforce : velAlignmentForce P (V t i - vl t) =
        if i = 0 then vec2 (-((1 + t / 2) ^ 3)⁻¹) 0 else vec2 (((1 + t / 2) ^ 3)⁻¹) 0 := by
      rw [velAlignmentForce_def, hnormV, hg_eq, hsqrt_v]
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp only [V, vl, ↓reduceIte, sub_zero, vec2, zero_smul, add_zero]
        rw [smul_smul]
        congr 1
        dsimp only [v]
        field_simp [show (1 + t / 2) ≠ 0 by linarith]
      · simp only [V, vl, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, sub_zero, vec2,
          zero_smul, add_zero]
        rw [smul_smul]
        congr 1
        dsimp only [v]
        field_simp [show (1 + t / 2) ≠ 0 by linarith]
    have hrhs : P.M⁻¹ • (conservativeForce P (Q t) i + dissipativeForce P (Q t) (V t) i +
        selfPropulsionForce P (Q t i) (ql t) (V t i) (vl t)) =
        if i = 0 then vec2 (-((1 + t / 2) ^ 3)⁻¹) 0 else vec2 (((1 + t / 2) ^ 3)⁻¹) 0 := by
      rw [selfPropulsionForce_def, hC0 i, hD0 i, hP0, hVforce, add_zero, zero_add, zero_add]
      change (1 : ℝ)⁻¹ • _ = _
      rw [inv_one, one_smul]
    rw [hrhs]
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · refine ⟨?_, ?_⟩
      · simpa [Q, V] using hasDerivAt_vec2 (hq_deriv t ht) (hasDerivAt_const t (0 : ℝ))
      · simpa [V] using hasDerivAt_vec2 (hv_deriv t ht) (hasDerivAt_const t (0 : ℝ))
    · refine ⟨?_, ?_⟩
      · simpa [Q, V] using hasDerivAt_vec2 (hq_deriv t ht).neg (hasDerivAt_const t (0 : ℝ))
      · simpa [V] using hasDerivAt_vec2 (hv_deriv t ht).neg (hasDerivAt_const t (0 : ℝ))
  have hV_ne : V 0 0 ≠ V 0 1 := by
    intro h
    have h0 := congrArg (fun x : AgentVec 2 ↦ x 0) h
    norm_num [V, v, vec2] at h0
  have hV_ne_vl : V 0 0 ≠ vl 0 := by
    intro h
    have h0 := congrArg (fun x : AgentVec 2 ↦ x 0) h
    norm_num [V, vl, v, vec2] at h0
  exact ⟨P, ql, vl, Q, V, by norm_num [P], by norm_num [P], rfl, hh_cont, hg_cont, hL, hsol,
    hV_ne, hV_ne_vl, exhibitsProperExactFlocking_of_zero_leader_acc P hL hsol hh_cont hg_cont
      (by norm_num [P]) (by norm_num [P]) rfl⟩

/-! ### 3. Boundary sharpness of `strictProximityGraph` vs. `proximityGraph` -/

/-- Counterexample showing that attractor velocity consensus fails for
the closed proximity graph `proximityGraph` (`‖X_i - X_j‖ ≤ r_D`): agent `0` rests at the origin
while agent `1` orbits on the circle of radius `r_D = 2` with unit speed `≤ v_0 = 2`, so
`dissipationRate = 0` for all `t ≥ 0` and `(proximityGraph P (X 0)).Adj 0 1`, yet
`W t 0 ≠ W t 1` for every `t ≥ 0`. -/
theorem counterexample_attractor_proximityGraph_boundary :
    ∃ (P : FlockingParams) (X W : ℝ → AgentConfig 2 2),
      HasSmoothGeneratingFuncs P ∧ 0 < P.α ∧ 0 < P.β ∧ 0 < P.v0 ∧
      (∀ s, 0 ≤ s → s < P.rD → 0 < P.wD s) ∧
      IsMovingFrameSolution P (fun _ ↦ 0) X W ∧
      (∀ t ≥ 0, dissipationRate P (X t) (W t) = 0) ∧
      (proximityGraph P (X 0)).Adj 0 1 ∧
      ∀ t ≥ 0, W t 0 ≠ W t 1 := by
  obtain ⟨hw1_nn, hw1_le1, hw1_anti, hw1_c1, hw1_supp, _⟩ := hermiteBump_spec zero_lt_one
  obtain ⟨hw2_nn, hw2_le1, hw2_anti, hw2_c1, hw2_supp, hw2_pos⟩ :=
    hermiteBump_spec (by norm_num : (0 : ℝ) < 2)
  let P : FlockingParams :=
    { M := 1, hM := zero_lt_one, A := 1, hA := zero_lt_one, rC := 1, hrC := zero_lt_one,
      wC := hermiteBump 1, hwC_nonneg := fun s _ ↦ hw1_nn s,
      hwC_le_one := fun s _ ↦ hw1_le1 s, hwC_anti := hw1_anti,
      hwC_c1 := hw1_c1, hwC_supp := hw1_supp, B := 1, hB := zero_lt_one, rD := 2,
      hrD := by norm_num, wD := hermiteBump 2, hwD_nonneg := fun s _ ↦ hw2_nn s,
      hwD_le_one := fun s _ ↦ hw2_le1 s,
      hwD_anti := hw2_anti, hwD_c1 := hw2_c1, hwD_supp := hw2_supp, α := 1 / 2,
      hα := by norm_num, r0 := 1, hr0 := zero_le_one, k := fun s ↦ (s - 1) ^ 2,
      hk_pos := fun _ hs ↦ sq_pos_of_pos (sub_pos.mpr hs),
      hk_mono := fun s₁ hs₁ _ _ h12 ↦ by
        have h1 : 0 < s₁ - 1 := sub_pos.mpr hs₁
        nlinarith,
      β := 1, hβ := zero_le_one, v0 := 2, hv0 := by norm_num, p := fun s ↦ (s - 2) ^ 2,
      hp_pos := fun _ hs ↦ sq_pos_of_pos (sub_pos.mpr hs),
      hp_mono := fun s₁ hs₁ _ _ h12 ↦ by
        have h1 : 0 < s₁ - 2 := sub_pos.mpr hs₁
        nlinarith }
  have hsmooth : HasSmoothGeneratingFuncs P := by
    rw [hasSmoothGeneratingFuncs_iff]
    refine ⟨?_, ?_⟩
    · have heq : hGen P = fun s ↦ if s ≤ 1 then 0 else (1 / 2 : ℝ) * ((s - 1) ^ 2 / s) := by
        ext s; rw [hGen_def]
      rw [heq]
      exact (contDiff_one_quadCutoff zero_lt_one).contDiffOn
    · have heq : gGen P = fun s ↦ if s ≤ 2 then 0 else (1 : ℝ) * ((s - 2) ^ 2 / s) := by
        ext s; rw [gGen_def]
      rw [heq]
      exact (contDiff_one_quadCutoff (by norm_num)).contDiffOn
  let X : ℝ → AgentConfig 2 2 := fun t i ↦
    if i = 0 then 0 else vec2 (2 * Real.cos (t / 2)) (2 * Real.sin (t / 2))
  let W : ℝ → AgentConfig 2 2 := fun t i ↦
    if i = 0 then 0 else vec2 (-Real.sin (t / 2)) (Real.cos (t / 2))
  have hnormX1 : ∀ t : ℝ, ‖X t 1‖ = 2 := fun t ↦ by
    have hsq : ‖X t 1‖ ^ 2 = 4 := by
      simp only [X, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, norm_sq_vec2]
      nlinarith [Real.cos_sq_add_sin_sq (t / 2)]
    nlinarith [norm_nonneg (X t 1)]
  have hnormW1 : ∀ t : ℝ, ‖W t 1‖ = 1 := fun t ↦ by
    have hsq : ‖W t 1‖ ^ 2 = 1 := by
      simp only [W, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, norm_sq_vec2]
      nlinarith [Real.cos_sq_add_sin_sq (t / 2)]
    nlinarith [norm_nonneg (W t 1)]
  have hdist01 : ∀ t : ℝ, ‖X t 0 - X t 1‖ = 2 := fun t ↦ by
    simp only [X, ↓reduceIte, zero_sub, norm_neg]
    exact hnormX1 t
  have hsol : IsMovingFrameSolution P (fun _ ↦ 0) X W := by
    rw [isMovingFrameSolution_iff]
    intro t _ i
    have hC0 : conservativeForce P (X t) i = 0 := by
      rw [conservativeForce_eq_sum_univ, Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · rw [pairConservativeForce_self, zero_add, pairConservativeForce_def, hdist01 t,
          P.hwC_supp 2 (by norm_num [P]), mul_zero, zero_smul]
      · rw [pairConservativeForce_self, add_zero, pairConservativeForce_def, norm_sub_rev,
          hdist01 t, P.hwC_supp 2 (by norm_num [P]), mul_zero, zero_smul]
    have hD0 : dissipativeForce P (X t) (W t) i = 0 := by
      rw [dissipativeForce_eq_sum_univ, Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · rw [pairDissipativeForce_self, zero_add, pairDissipativeForce_def, hdist01 t,
          P.hwD_supp 2 (by norm_num [P]), mul_zero, neg_zero, zero_smul]
      · rw [pairDissipativeForce_self, add_zero, pairDissipativeForce_def, norm_sub_rev,
          hdist01 t, P.hwD_supp 2 (by norm_num [P]), mul_zero, neg_zero, zero_smul]
    have hV0 : velAlignmentForce P (W t i) = 0 := by
      refine velAlignmentForce_of_norm_le P ?_
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp [W, P]
      · rw [hnormW1 t]
        norm_num [P]
    have hhalf : HasDerivAt (fun τ : ℝ ↦ τ / 2) (1 / 2 : ℝ) t := (hasDerivAt_id' t).div_const 2
    have hcos_d : HasDerivAt (fun τ : ℝ ↦ Real.cos (τ / 2)) (-(1 / 2) * Real.sin (t / 2)) t := by
      simpa [Function.comp_def, neg_mul, mul_comm] using (Real.hasDerivAt_cos (t / 2)).comp t hhalf
    have hsin_d : HasDerivAt (fun τ : ℝ ↦ Real.sin (τ / 2)) ((1 / 2) * Real.cos (t / 2)) t := by
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (t / 2)).comp t hhalf
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · have hP0 : posAlignmentForce P (X t 0) = 0 :=
        posAlignmentForce_of_norm_le P (by simp [X, P])
      rw [hC0, hD0, hP0, hV0]
      simp only [X, W, ↓reduceIte, add_zero, smul_zero, sub_zero]
      exact ⟨hasDerivAt_const t 0, hasDerivAt_const t 0⟩
    · have hh2 : hGen P 2 = 1 / 4 := by
        rw [hGen_of_gt P (by norm_num [P])]
        norm_num [P]
      have hP1 : posAlignmentForce P (X t 1) =
          vec2 (-(1 / 2) * Real.cos (t / 2)) (-(1 / 2) * Real.sin (t / 2)) := by
        rw [posAlignmentForce_def, hnormX1 t, hh2]
        simp only [X, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, vec2]
        module
      rw [hC0, hD0, hP1, hV0, zero_add, zero_add, add_zero, sub_zero]
      change HasDerivAt (fun τ ↦ X τ 1) (W t 1) t ∧
        HasDerivAt (fun τ ↦ W τ 1)
          ((1 : ℝ)⁻¹ • vec2 (-(1 / 2) * Real.cos (t / 2)) (-(1 / 2) * Real.sin (t / 2))) t
      rw [inv_one, one_smul]
      refine ⟨?_, ?_⟩
      · have h1 : HasDerivAt (fun τ : ℝ ↦ 2 * Real.cos (τ / 2)) (-Real.sin (t / 2)) t := by
          refine (hcos_d.const_mul (2 : ℝ)).congr_deriv ?_; ring
        have h2 : HasDerivAt (fun τ : ℝ ↦ 2 * Real.sin (τ / 2)) (Real.cos (t / 2)) t := by
          refine (hsin_d.const_mul (2 : ℝ)).congr_deriv ?_; ring
        simpa [X, W] using hasDerivAt_vec2 h1 h2
      · have h1 : HasDerivAt (fun τ : ℝ ↦ -Real.sin (τ / 2)) (-(1 / 2) * Real.cos (t / 2)) t := by
          refine hsin_d.neg.congr_deriv ?_; ring
        simpa [W] using hasDerivAt_vec2 h1 hcos_d
  have hdiss : ∀ t ≥ 0, dissipationRate P (X t) (W t) = 0 := fun t _ ↦ by
    rw [dissipationRate_eq_zero_iff]
    refine ⟨fun i j hij hwD ↦ ?_, fun i ↦ ?_⟩
    · exfalso
      have hdist_ij : ‖X t i - X t j‖ = 2 := by
        rcases fin2_eq_zero_or_one i with rfl | rfl <;>
          rcases fin2_eq_zero_or_one j with rfl | rfl
        · exact False.elim (hij rfl)
        · exact hdist01 t
        · rw [norm_sub_rev]; exact hdist01 t
        · exact False.elim (hij rfl)
      rw [hdist_ij, P.hwD_supp 2 (by norm_num [P])] at hwD
      exact lt_irrefl 0 hwD
    · rw [gGen_mul_sq_eq_zero_iff P (by norm_num [P])]
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp [W, P]
      · rw [hnormW1 t]; norm_num [P]
  have hadj : (proximityGraph P (X 0)).Adj 0 1 := by
    rw [proximityGraph_adj]
    exact ⟨by decide, by rw [hdist01 0]⟩
  have hne : ∀ t ≥ 0, W t 0 ≠ W t 1 := fun t _ heq ↦ by
    have h0 : ‖W t 0‖ = 0 := by simp [W]
    have h1 := hnormW1 t
    rw [← heq, h0] at h1
    norm_num at h1
  exact ⟨P, X, W, hsmooth, by norm_num [P], by norm_num [P], by norm_num [P], hw2_pos, hsol,
    hdiss, hadj, hne⟩

/-! ### 4. Non-vacuity witness for braking-leader energy growth (Remark 2) -/

/-- Non-vacuity witness for Remark 2 (`energy_deriv_pos_of_braking_leader`): explicit `N = 2`,
`d = 2` trajectory with `C^1` generating functions,
`α, β > 0`, and a braking virtual leader `f^L(0) = -λ w` producing strictly positive instantaneous
energy growth `dE/dt|_{t=0} = (-g(‖w‖) + M λ) · 2 ‖w‖^2 > 0`. -/
theorem exists_braking_leader_energy_growth_witness :
    ∃ (P : FlockingParams) (ql vl fL : ℝ → AgentVec 2) (X W : ℝ → AgentConfig 2 2)
      (w : AgentVec 2) (lam : ℝ),
      HasSmoothGeneratingFuncs P ∧ 0 < P.α ∧ 0 < P.β ∧
      IsVirtualLeader ql vl fL ∧ IsMovingFrameSolution P fL X W ∧
      w ≠ 0 ∧ 0 < lam ∧ (∀ i : Fin 2, W 0 i = w) ∧ fL 0 = -lam • w ∧
      gGen P ‖w‖ < P.M * lam ∧
      HasDerivAt (fun τ ↦ totalEnergy P (X τ) (W τ))
        ((-gGen P ‖w‖ + P.M * lam) * (2 : ℝ) * ‖w‖ ^ 2) 0 ∧
      0 < (-gGen P ‖w‖ + P.M * lam) * (2 : ℝ) * ‖w‖ ^ 2 := by
  obtain ⟨hw_nn, hw_le1, hw_anti, hw_c1, hw_supp, _⟩ := hermiteBump_spec zero_lt_one
  let P : FlockingParams :=
    { M := 1, hM := zero_lt_one, A := 1, hA := zero_lt_one, rC := 1, hrC := zero_lt_one,
      wC := hermiteBump 1, hwC_nonneg := fun s _ ↦ hw_nn s,
      hwC_le_one := fun s _ ↦ hw_le1 s, hwC_anti := hw_anti,
      hwC_c1 := hw_c1, hwC_supp := hw_supp, B := 1, hB := zero_lt_one, rD := 1, hrD := zero_lt_one,
      wD := hermiteBump 1, hwD_nonneg := fun s _ ↦ hw_nn s,
      hwD_le_one := fun s _ ↦ hw_le1 s, hwD_anti := hw_anti,
      hwD_c1 := hw_c1, hwD_supp := hw_supp, α := 1, hα := zero_le_one, r0 := 10,
      hr0 := by norm_num, k := fun s ↦ (s - 10) ^ 2,
      hk_pos := fun _ hs ↦ sq_pos_of_pos (sub_pos.mpr hs),
      hk_mono := fun s₁ hs₁ _ _ h12 ↦ by
        have h1 : 0 < s₁ - 10 := sub_pos.mpr hs₁
        nlinarith,
      β := 1, hβ := zero_le_one, v0 := 3, hv0 := by norm_num, p := fun s ↦ (s - 3) ^ 2,
      hp_pos := fun _ hs ↦ sq_pos_of_pos (sub_pos.mpr hs),
      hp_mono := fun s₁ hs₁ _ _ h12 ↦ by
        have h1 : 0 < s₁ - 3 := sub_pos.mpr hs₁
        nlinarith }
  have hsmooth : HasSmoothGeneratingFuncs P := by
    rw [hasSmoothGeneratingFuncs_iff]
    refine ⟨?_, ?_⟩
    · have heq : hGen P = fun s ↦ if s ≤ 10 then 0 else (1 : ℝ) * ((s - 10) ^ 2 / s) := by
        ext s; rw [hGen_def]
      rw [heq]
      exact (contDiff_one_quadCutoff (by norm_num)).contDiffOn
    · have heq : gGen P = fun s ↦ if s ≤ 3 then 0 else (1 : ℝ) * ((s - 3) ^ 2 / s) := by
        ext s; rw [gGen_def]
      rw [heq]
      exact (contDiff_one_quadCutoff (by norm_num)).contDiffOn
  let x : ℝ → ℝ := fun t ↦ 3 - (3 + 2 * t) * Real.exp (-t)
  let w : ℝ → ℝ := fun t ↦ (1 + 2 * t) * Real.exp (-t)
  let w' : ℝ → ℝ := fun t ↦ (1 - 2 * t) * Real.exp (-t)
  let ql : ℝ → AgentVec 2 := fun t ↦ vec2 (-x t) 0
  let vl : ℝ → AgentVec 2 := fun t ↦ vec2 (-w t) 0
  let fL : ℝ → AgentVec 2 := fun t ↦ vec2 (-w' t) 0
  let X : ℝ → AgentConfig 2 2 := fun t i ↦ if i = 0 then vec2 (x t) 2 else vec2 (x t) (-2)
  let W : ℝ → AgentConfig 2 2 := fun t _ ↦ vec2 (w t) 0
  have hexp_d : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := fun t ↦ by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg
  have hx_d : ∀ t : ℝ, HasDerivAt x (w t) t := fun t ↦ by
    have hl : HasDerivAt (fun τ : ℝ ↦ 3 + 2 * τ) 2 t := by
      simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add (3 : ℝ)
    refine ((hasDerivAt_const t (3 : ℝ)).fun_sub (hl.fun_mul (hexp_d t))).congr_deriv ?_
    dsimp only [w]
    ring
  have hw_d : ∀ t : ℝ, HasDerivAt w (w' t) t := fun t ↦ by
    have hl : HasDerivAt (fun τ : ℝ ↦ 1 + 2 * τ) 2 t := by
      simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add (1 : ℝ)
    refine (hl.fun_mul (hexp_d t)).congr_deriv ?_
    dsimp only [w']
    ring
  have hL : IsVirtualLeader ql vl fL := by
    rw [isVirtualLeader_iff]
    refine ⟨?_, fun t _ ↦ ⟨hasDerivAt_vec2 (hx_d t).neg (hasDerivAt_const t 0),
      hasDerivAt_vec2 (hw_d t).neg (hasDerivAt_const t 0)⟩⟩
    have hfL_eq : fL = fun t ↦ (-((1 - 2 * t) * Real.exp (-t))) •
        EuclideanSpace.single 0 (1 : ℝ) := by
      ext t
      simp [fL, w', vec2]
    rw [hfL_eq]
    refine (((contDiff_const.sub (contDiff_const.mul contDiff_id)).mul
      (Real.contDiff_exp.comp contDiff_id.neg)).neg).smul contDiff_const
  have hsol : IsMovingFrameSolution P fL X W := by
    rw [isMovingFrameSolution_iff]
    intro t ht i
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_mul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1t_le : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hx_nonneg : 0 ≤ x t := by
      have hle : (3 + 2 * t) * Real.exp (-t) ≤ 3 := by
        calc (3 + 2 * t) * Real.exp (-t)
            ≤ (3 * (1 + t)) * Real.exp (-t) :=
              mul_le_mul_of_nonneg_right (by linarith) hexp_pos.le
          _ ≤ (3 * Real.exp t) * Real.exp (-t) :=
              mul_le_mul_of_nonneg_right (by linarith) hexp_pos.le
          _ = 3 * (Real.exp t * Real.exp (-t)) := by ring
          _ = 3 := by rw [hexp_mul, mul_one]
      dsimp only [x]
      linarith
    have hx_le3 : x t ≤ 3 := by
      have hnn : 0 ≤ (3 + 2 * t) * Real.exp (-t) := mul_nonneg (by linarith) hexp_pos.le
      dsimp only [x]
      linarith
    have hw_nonneg : 0 ≤ w t := mul_nonneg (by linarith) hexp_pos.le
    have hw_le3 : w t ≤ 3 := by
      calc (1 + 2 * t) * Real.exp (-t)
          ≤ (2 * (1 + t)) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right (by linarith) hexp_pos.le
        _ ≤ (2 * Real.exp t) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right (by linarith) hexp_pos.le
        _ = 2 * (Real.exp t * Real.exp (-t)) := by ring
        _ = 2 := by rw [hexp_mul, mul_one]
        _ ≤ 3 := by norm_num
    have hdist01 : ‖X t 0 - X t 1‖ = 4 := by
      have hsub : X t 0 - X t 1 = vec2 0 4 := by
        simp only [X, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, vec2]
        module
      have hsq : ‖vec2 0 4‖ ^ 2 = 16 := by rw [norm_sq_vec2]; norm_num
      rw [hsub]
      nlinarith [norm_nonneg (vec2 0 4)]
    have hC0 : conservativeForce P (X t) i = 0 := by
      rw [conservativeForce_eq_sum_univ, Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · rw [pairConservativeForce_self, zero_add, pairConservativeForce_def, hdist01,
          P.hwC_supp 4 (by norm_num [P]), mul_zero, zero_smul]
      · rw [pairConservativeForce_self, add_zero, pairConservativeForce_def, norm_sub_rev,
          hdist01, P.hwC_supp 4 (by norm_num [P]), mul_zero, zero_smul]
    have hD0 : dissipativeForce P (X t) (W t) i = 0 := by
      rw [dissipativeForce_eq_sum_univ, Fin.sum_univ_two]
      simp [W, pairDissipativeForce_def]
    have hnormX_le : ‖X t i‖ ≤ P.r0 := by
      have hsq : ‖X t i‖ ^ 2 ≤ 10 ^ 2 := by
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · simp only [X, ↓reduceIte, norm_sq_vec2]
          nlinarith
        · simp only [X, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, norm_sq_vec2]
          nlinarith
      change ‖X t i‖ ≤ 10
      nlinarith [norm_nonneg (X t i)]
    have hP0 : posAlignmentForce P (X t i) = 0 := posAlignmentForce_of_norm_le P hnormX_le
    have hV0 : velAlignmentForce P (W t i) = 0 := by
      refine velAlignmentForce_of_norm_le P ?_
      simp only [W, norm_vec2_zero_snd, abs_of_nonneg hw_nonneg]
      exact hw_le3
    rw [hC0, hD0, hP0, hV0, add_zero, add_zero, add_zero, smul_zero, zero_sub]
    have hneg_fL : -fL t = vec2 (w' t) 0 := by
      simp only [fL, vec2]
      module
    rw [hneg_fL]
    refine ⟨?_, hasDerivAt_vec2 (hw_d t) (hasDerivAt_const t 0)⟩
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · simpa [X, W] using hasDerivAt_vec2 (hx_d t) (hasDerivAt_const t (2 : ℝ))
    · simpa [X, W] using hasDerivAt_vec2 (hx_d t) (hasDerivAt_const t (-2 : ℝ))
  let wVec : AgentVec 2 := vec2 1 0
  have hwVec_norm : ‖wVec‖ = 1 := by
    rw [norm_vec2_zero_snd, abs_one]
  have hwVec_ne : wVec ≠ 0 := norm_ne_zero_iff.mp (by rw [hwVec_norm]; exact one_ne_zero)
  have hW0 : ∀ i : Fin 2, W 0 i = wVec := fun _ ↦ by
    simp [W, w, wVec]
  have hfL0 : fL 0 = -(1 : ℝ) • wVec := by
    simp only [fL, w', wVec, mul_zero, sub_zero, neg_zero, Real.exp_zero, mul_one, vec2]
    module
  have hlam : gGen P ‖wVec‖ < P.M * 1 := by
    rw [hwVec_norm, gGen_of_le P (by norm_num [P])]
    norm_num [P]
  have hgrow := energy_deriv_pos_of_braking_leader P hsol
    (continuous_hGen_of_continuousOn ((hasSmoothGeneratingFuncs_iff P).mp hsmooth).1.continuousOn)
    le_rfl (by norm_num) hwVec_ne hW0 hfL0 hlam
  exact ⟨P, ql, vl, fL, X, W, wVec, 1, hsmooth, by norm_num [P], by norm_num [P], hL, hsol,
    hwVec_ne, zero_lt_one, hW0, hfL0, hlam, hgrow.1, hgrow.2⟩

end

end Papers.arxiv_2311_05181
