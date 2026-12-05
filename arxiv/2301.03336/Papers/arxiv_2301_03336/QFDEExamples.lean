module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amor Fahem, Aref Jeribi, Najib Kaddachi,
   "On existence theorems of a functional differential equations in partially ordered Banach
   algebras", arXiv:2301.03336v1, https://arxiv.org/abs/2301.03336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03336.BlockMatrixFixedPoints
public import Papers.arxiv_2301_03336.QFDE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Concrete Instantiations on $C([0, 1], \mathbb{R})$

This module provides unconditional, non-degenerate joint-hypothesis instantiations on the
infinite-dimensional partially ordered Banach algebra $C([0, 1], \mathbb{R})$ for all main
results of Fahem, Jeribi, and Kaddachi (`arXiv:2301.03336v1`), Sections 2–5:

- **Section 5**: Concrete genuinely coupled nonlinear quadratic functional differential equation on
  $C([0, 1], \mathbb{R})$ with strictly positive non-constant coupling $b(t) = (1 + t) / 4$,
  verifying joint consistency and non-vacuity of `exists_qfde_solution`, `IsQFDELowerSolution`,
  `IsQFDEUpperSolution`, and `IsQFDESolution` (with non-constant second component
  $y(1) < 1 = y(0)$).
- **Sections 2–4**: Unconditional joint-hypothesis witnesses on $C([0, 1], \mathbb{R})$ using the
  nonlinear monotone saturation operator `satOp`, the compact nonlinear Volterra integral operator
  `volterraOp`, and the linear contraction $y \mapsto \frac{1}{2} y$, instantiating all 11
  fixed-point theorems and corollaries of Sections 2, 3, and 4 (Theorems 2.1–2.3, Theorems
  3.1–3.2, Theorems 4.1–4.2, and Corollaries 4.1–4.4) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_03336.satFun`: monotone rational saturation nonlinearity used in the
  concrete QFDE and operator instantiations.
- `Papers.arxiv_2301_03336.exists_qfde_solution_concrete_example`: concrete nonlinear coupled
  QFDE on $C([0, 1], \mathbb{R})$ with $b(t) = (1 + t)/4 > 0$, lower solution $(0, 1)$, upper
  solution $(1, 1)$, and an actual solution `(x, y)` satisfying `y(1) < 1`.
- `Papers.arxiv_2301_03336.satOp`, `Papers.arxiv_2301_03336.volterraOp`: reusable nonlinear
  monotone Nemytskii saturation and compact Volterra integral operators on
  $C([0, 1], \mathbb{R})$.
- `Papers.arxiv_2301_03336.witness_section2_theorems`: joint-hypothesis instantiation of
  Theorems 2.1, 2.2, and 2.3 on $C([0, 1], \mathbb{R})$.
- `Papers.arxiv_2301_03336.witness_section3_theorems`: joint-hypothesis instantiation of
  Theorems 3.1 and 3.2 on $\overline{B}(0, 2) \subseteq C([0, 1], \mathbb{R})$.
- `Papers.arxiv_2301_03336.witness_section4_theorems`: joint-hypothesis instantiation of
  Theorems 4.1–4.2 and Corollaries 4.1–4.4 on $C([0, 1], \mathbb{R})$.
-/

public section

namespace Papers.arxiv_2301_03336

open Set Filter Metric Bornology Topology MeasureTheory intervalIntegral NNReal

section ConcreteInstantiation

/-- Monotone rational saturation function `φ(r) = (1/4) * max r 0 / (1 + max r 0)` used in
`exists_qfde_solution_concrete_example`. -/
noncomputable def satFun (r : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (max r 0 / (1 + max r 0))

private theorem satFun_continuous : Continuous satFun := by
  unfold satFun
  refine continuous_const.mul ((continuous_id.max continuous_const).div
    (continuous_const.add (continuous_id.max continuous_const)) fun r ↦ ?_)
  have : 0 ≤ max r 0 := le_max_right r 0
  linarith

private theorem satFun_nonneg (r : ℝ) : 0 ≤ satFun r := by
  unfold satFun
  have h1 : 0 ≤ max r 0 := le_max_right r 0
  have h2 : 0 ≤ max r 0 / (1 + max r 0) := div_nonneg h1 (by linarith)
  linarith

private theorem satFun_le_quarter (r : ℝ) : satFun r ≤ 1 / 4 := by
  unfold satFun
  have h1 : 0 ≤ max r 0 := le_max_right r 0
  have h2 : max r 0 / (1 + max r 0) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  linarith

private theorem satFun_lip {x y : ℝ} (hxy : y ≤ x) :
    0 ≤ satFun x - satFun y ∧ satFun x - satFun y ≤ (1 / 4 : ℝ) * (x - y) / (1 + (x - y)) := by
  unfold satFun
  set a := max x 0
  set b := max y 0
  have ha : 0 ≤ a := le_max_right x 0
  have hb : 0 ≤ b := le_max_right y 0
  have hba : b ≤ a := max_le_max_right 0 hxy
  have hab_le : a - b ≤ x - y := by
    rcases le_total x 0 with hx0 | hx0
    · have hy0 : y ≤ 0 := hxy.trans hx0
      simp [a, b, max_eq_right hx0, max_eq_right hy0]
      linarith
    · rcases le_total y 0 with hy0 | hy0
      · simp [a, b, max_eq_left hx0, max_eq_right hy0]
        linarith
      · simp [a, b, max_eq_left hx0, max_eq_left hy0]
  have hdiff : (1 / 4 : ℝ) * (a / (1 + a)) - (1 / 4 : ℝ) * (b / (1 + b)) =
      (1 / 4 : ℝ) * (a - b) / ((1 + a) * (1 + b)) := by
    field_simp [(by linarith : (1 + a) ≠ 0), (by linarith : (1 + b) ≠ 0)]
    ring
  rw [hdiff]
  refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
  have hden : 1 + (a - b) ≤ (1 + a) * (1 + b) := by
    have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
    calc
      1 + (a - b) ≤ 1 + a + b + a * b := by linarith
      _ = (1 + a) * (1 + b) := by ring
  have hmono_quot : (a - b) / (1 + (a - b)) ≤ (x - y) / (1 + (x - y)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  calc
    (1 / 4 : ℝ) * (a - b) / ((1 + a) * (1 + b))
        ≤ (1 / 4 : ℝ) * (a - b) / (1 + (a - b)) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) hden
    _ = (1 / 4 : ℝ) * ((a - b) / (1 + (a - b))) := by ring
    _ ≤ (1 / 4 : ℝ) * ((x - y) / (1 + (x - y))) :=
      mul_le_mul_of_nonneg_left hmono_quot (by norm_num)
    _ = (1 / 4 : ℝ) * (x - y) / (1 + (x - y)) := by ring

/-- Concrete non-vacuity witness on `C([0, 1], ℝ)` establishing that all hypotheses of
`exists_qfde_solution`, `IsQFDELowerSolution`, `IsQFDEUpperSolution`, and `IsQFDESolution` are
jointly consistent and inhabited by a genuinely coupled nonlinear QFDE with strictly positive
non-constant coupling `b(t) = (1 + t) / 4` and non-constant solution component `y(1) < 1`:
- `T = 1`, `λ = 1`, `b(t) = (1 + t) / 4 > 0`,
- `f₁(t, x) = (1/4) max(x, 0) / (1 + max(x, 0))`,
- `f₂(t, y) = 1 + (1/4) max(y, 0) / (1 + max(y, 0))`,
- `g(t, y) = 1/4 + (1/4) max(y, 0) / (1 + max(y, 0))`,
- `p(t, u) = (1/2) u`,
- `(x₀, y₀) = (0, 1)`, lower solution `(0, 1)`, upper solution `(1, 1)`. -/
theorem exists_qfde_solution_concrete_example :
    let h01 : (0 : ℝ) < 1 := zero_lt_one
    let lam : ℝ := 1
    let b : ℝ → ℝ := fun t ↦ (1 + t) / 4
    let f₁ : ℝ → ℝ → ℝ := fun _ x ↦ satFun x
    let f₂ : ℝ → ℝ → ℝ := fun _ y ↦ 1 + satFun y
    let g : ℝ → ℝ → ℝ := fun _ y ↦ 1 / 4 + satFun y
    let p : ℝ → ℝ → ℝ := fun _ u ↦ (1 / 2 : ℝ) * u
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < b t) ∧
    (∃ low : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
      IsQFDELowerSolution h01 lam b f₁ f₂ g p 0 1 low) ∧
    (∃ upp : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
      IsQFDEUpperSolution h01 lam b f₁ f₂ g p 0 1 upp) ∧
    (∃ sol : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
      IsQFDESolution h01 lam b f₁ f₂ g p 0 1 sol ∧
        sol.2 ⟨1, right_mem_Icc.2 h01.le⟩ < 1) := by
  intro h01 lam b f₁ f₂ g p
  have hb_cont : Continuous b := (continuous_const.add continuous_id).div_const 4
  have hb_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < b t := fun t ht ↦ by
    dsimp [b]
    linarith [ht.1]
  have hb_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t := fun t ht ↦ (hb_pos t ht).le
  have hf₁_cont : Continuous (Function.uncurry f₁) := satFun_continuous.comp continuous_snd
  have hf₂_cont : Continuous (Function.uncurry f₂) :=
    continuous_const.add (satFun_continuous.comp continuous_snd)
  have hg_cont : Continuous (Function.uncurry g) :=
    continuous_const.add (satFun_continuous.comp continuous_snd)
  have hf₂_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, 0 < f₂ t y := fun _ _ y ↦ by
    dsimp [f₂]
    linarith [satFun_nonneg y]
  have hlow : ∃ low : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
      IsQFDELowerSolution h01 lam b f₁ f₂ g p 0 1 low := by
    let u0 : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun _ ↦ 0, continuous_const⟩
    let v0 : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun _ ↦ 1, continuous_const⟩
    refine ⟨(u0, v0), fun t ↦ (hf₂_pos t.1 t.2 (v0 t)).ne',
      fun t ↦ by have := mul_nonneg (hb_nonneg t.1 t.2) (abs_nonneg (u0 t)); linarith,
      ⟨fun _ ↦ 0, continuous_const, fun t ↦ ?_, fun t ↦ ?_⟩,
      fun t ↦ ?_, ?_, ?_⟩
    · have hq_zero : qfdeQuotient h01.le f₁ f₂ u0 v0 = fun _ ↦ 0 := by
        ext s
        rw [qfdeQuotient_apply]
        dsimp [u0, v0, f₁, satFun]
        norm_num
      rw [hq_zero]
      exact (hasDerivAt_const t.1 (0 : ℝ)).hasDerivWithinAt
    · rw [qfdeQuotient_apply]
      dsimp [u0, v0, f₁, g, lam, satFun]
      norm_num
    · dsimp [u0, v0, p]
      norm_num
    · dsimp [u0]; rfl
    · dsimp [v0]; rfl
  have hupp : ∃ upp : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
      IsQFDEUpperSolution h01 lam b f₁ f₂ g p 0 1 upp := by
    let u1 : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun _ ↦ 1, continuous_const⟩
    let v1 : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun _ ↦ 1, continuous_const⟩
    refine ⟨(u1, v1), fun t ↦ (hf₂_pos t.1 t.2 (v1 t)).ne',
      fun t ↦ by have := mul_nonneg (hb_nonneg t.1 t.2) (abs_nonneg (u1 t)); linarith,
      ⟨fun _ ↦ 0, continuous_const, fun t ↦ ?_, fun t ↦ ?_⟩,
      fun t ↦ ?_, ?_, ?_⟩
    · have hq_const : qfdeQuotient h01.le f₁ f₂ u1 v1 = fun _ ↦ (7 / 9 : ℝ) := by
        ext s
        rw [qfdeQuotient_apply]
        dsimp [u1, v1, f₁, f₂, satFun]
        norm_num
      rw [hq_const]
      exact (hasDerivAt_const t.1 (7 / 9 : ℝ)).hasDerivWithinAt
    · rw [qfdeQuotient_apply]
      dsimp [u1, v1, f₁, f₂, g, lam, satFun]
      norm_num
    · dsimp [u1, v1, p]
      have hbt : 0 ≤ b t.1 := hb_nonneg t.1 t.2
      have hinv_le : (1 + b t.1 * |(1 : ℝ)|)⁻¹ ≤ 1 := by
        rw [abs_one, mul_one]
        exact inv_le_one_of_one_le₀ (by linarith)
      linarith
    · dsimp [u1]; norm_num
    · dsimp [v1]; norm_num
  have hsmall : let b_map : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ b t.1, hb_cont.comp continuous_subtype_val⟩
      let c := (0 - f₁ 0 0) / f₂ 0 1
      (1 / 4 : ℝ) * ((|c| + (1 / 2 : ℝ)) * ‖b_map‖ + 1) ≤ 1 := by
    dsimp only
    have hc : (0 - f₁ 0 0) / f₂ 0 1 = 0 := by
      dsimp [f₁, f₂, satFun]
      norm_num
    have hb_norm : ‖(⟨fun t : Icc (0 : ℝ) 1 ↦ b t.1,
        hb_cont.comp continuous_subtype_val⟩ : C(Icc (0 : ℝ) 1, ℝ))‖ ≤ 1 / 2 := by
      refine (ContinuousMap.norm_le _ (by norm_num)).2 fun t ↦ ?_
      rw [Real.norm_eq_abs]
      change |b t.1| ≤ 1 / 2
      rw [abs_of_pos (hb_pos t.1 t.2)]
      dsimp [b]
      linarith [t.2.2]
    rw [hc, abs_zero, zero_add]
    linarith
  obtain ⟨sol, hsol⟩ := exists_qfde_solution (lam := lam) (p := p) (x₀ := 0) (y₀ := 1)
    (L := 1 / 4) (K := 1) (k := 1 / 2) (h_bound := 1 / 2) h01 zero_le_one hb_cont hb_nonneg
    hf₁_cont hf₂_cont hg_cont hf₂_pos
    (by norm_num) zero_lt_one
    (fun _ _ x y hxy ↦ satFun_lip hxy)
    (fun _ _ x y hxy ↦ by
      obtain ⟨h0, hup⟩ := satFun_lip hxy
      dsimp [f₂]
      exact ⟨by linarith, by linarith⟩)
    (by norm_num)
    (fun _ _ u v ↦ by
      dsimp [p]
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
    (fun _ _ y ↦ by dsimp [g]; linarith [satFun_nonneg y])
    (fun _ _ y₁ y₂ hy ↦ by
      dsimp [g]
      have h0 := (satFun_lip hy).1
      linarith)
    (fun t ht y ↦ by
      have hle : ∫ s in (0 : ℝ)..t, g s y ≤ t * (1 / 2 : ℝ) := by
        have hle0 : ∫ s in (0 : ℝ)..t, g s y ≤ ∫ _ in (0 : ℝ)..t, (1 / 2 : ℝ) := by
          refine intervalIntegral.integral_mono_on ht.1
            intervalIntegrable_const intervalIntegrable_const fun s _ ↦ ?_
          dsimp [g]
          linarith [satFun_le_quarter y]
        simpa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using hle0
      have ht2 := ht.2
      linarith)
    (by dsimp [p]; norm_num)
    hsmall
  have hy1_lt : sol.2 ⟨1, right_mem_Icc.2 h01.le⟩ < 1 := by
    have hint := isQFDESolution_imp_integral h01 hg_cont hsol
    let t₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 h01.le⟩
    have hx1 := hint.2.2.2.1 t₁
    have hc : (0 - f₁ 0 0) / f₂ 0 1 = 0 := by
      dsimp [f₁, f₂, satFun]
      norm_num
    have hint_cont : Continuous fun s : ℝ ↦
        Real.exp (lam * s) * g s (extendIcc h01.le sol.2 s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hg_cont.comp (continuous_id.prodMk (continuous_extendIcc h01.le sol.2)))
    have hint_ge : (1 / 4 : ℝ) ≤ ∫ s in (0 : ℝ)..(1 : ℝ),
        Real.exp (lam * s) * g s (extendIcc h01.le sol.2 s) := by
      have hmono : ∫ _ in (0 : ℝ)..(1 : ℝ), (1 / 4 : ℝ) ≤
          ∫ s in (0 : ℝ)..(1 : ℝ), Real.exp (lam * s) * g s (extendIcc h01.le sol.2 s) := by
        refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          (hint_cont.intervalIntegrable 0 1) fun s hs ↦ ?_
        have hexp_ge : 1 ≤ Real.exp (lam * s) := by
          rw [Real.one_le_exp_iff]
          dsimp [lam]
          linarith [hs.1]
        have hg_ge : (1 / 4 : ℝ) ≤ g s (extendIcc h01.le sol.2 s) := by
          dsimp [g]
          linarith [satFun_nonneg (extendIcc h01.le sol.2 s)]
        nlinarith
      simpa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using hmono
    have hdiff_pos : 0 < sol.1 t₁ - satFun (sol.1 t₁) := by
      have hprod_pos : 0 < f₂ 1 (sol.2 t₁) *
          (Real.exp (-lam * 1) *
            ∫ s in (0 : ℝ)..(1 : ℝ), Real.exp (lam * s) * g s (extendIcc h01.le sol.2 s)) :=
        mul_pos (hf₂_pos 1 (right_mem_Icc.2 h01.le) (sol.2 t₁))
          (mul_pos (Real.exp_pos _) (by linarith))
      rw [hc, zero_mul, zero_add] at hx1
      have hx1' : sol.1 t₁ = satFun (sol.1 t₁) + f₂ 1 (sol.2 t₁) *
          (Real.exp (-lam * 1) *
            ∫ s in (0 : ℝ)..(1 : ℝ), Real.exp (lam * s) * g s (extendIcc h01.le sol.2 s)) := by
        simpa only [t₁, f₁] using hx1
      linarith
    have hx1_pos : 0 < sol.1 t₁ := by
      by_contra hle
      push Not at hle
      have hsat : satFun (sol.1 t₁) = 0 := by
        unfold satFun
        rw [max_eq_right hle]
        norm_num
      linarith
    have hy1_eq : sol.2 t₁ = (1 + b 1 * |sol.1 t₁|)⁻¹ := by
      have h := hsol.2.2.2.1 t₁
      dsimp [p] at h
      change sol.2 t₁ = (1 + b 1 * |sol.1 t₁|)⁻¹ - (1 / 2 : ℝ) * (1 + b 1 * |sol.1 t₁|)⁻¹ +
        (1 / 2 : ℝ) * sol.2 t₁ at h
      linarith
    rw [show sol.2 ⟨1, right_mem_Icc.2 h01.le⟩ = sol.2 t₁ from rfl, hy1_eq]
    refine inv_lt_one_of_one_lt₀ ?_
    have hb1 : b 1 = 1 / 2 := by dsimp [b]; norm_num
    rw [hb1, abs_of_pos hx1_pos]
    linarith
  exact ⟨hb_pos, hlow, hupp, ⟨sol, hsol, hy1_lt⟩⟩

end ConcreteInstantiation

section SectionTwoToFourWitnesses

open Dynamics
open scoped Pointwise

private theorem continuous_eval_c01 (t : Icc (0 : ℝ) 1) :
    Continuous fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f t :=
  Metric.continuous_iff.2 fun f ε hε ↦ ⟨ε, hε, fun f' hf' ↦ by
    rw [Real.dist_eq]
    have h0 := (f' - f).norm_coe_le_norm t
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs] at h0
    exact h0.trans_lt (dist_eq_norm f' f ▸ hf')⟩

/-- Module-local order-closed topology on `C([0, 1], ℝ)`. -/
local instance instOrderClosedTopologyExamplesC01 :
    OrderClosedTopology C(Icc (0 : ℝ) 1, ℝ) where
  isClosed_le' := by
    have heq : {p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ) | p.1 ≤ p.2} =
        ⋂ t : Icc (0 : ℝ) 1, {p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ) | p.1 t ≤ p.2 t} := by
      ext p; simp [ContinuousMap.le_def]
    rw [heq]
    exact isClosed_iInter fun t ↦ isClosed_le
      ((continuous_eval_c01 t).comp continuous_fst)
      ((continuous_eval_c01 t).comp continuous_snd)

/-- Module-local ordered additive monoid structure on `C([0, 1], ℝ)`. -/
local instance instIsOrderedAddMonoidExamplesC01 :
    IsOrderedAddMonoid C(Icc (0 : ℝ) 1, ℝ) where
  add_le_add_left _ _ hfg c t := add_le_add_left (hfg t) (c t)

/-- Module-local left positive multiplication monotonicity on `C([0, 1], ℝ)`. -/
local instance instPosMulMonoExamplesC01 : PosMulMono C(Icc (0 : ℝ) 1, ℝ) where
  mul_le_mul_of_nonneg_left _ ha _ _ hbc t := mul_le_mul_of_nonneg_left (hbc t) (ha t)

/-- Module-local right positive multiplication monotonicity on `C([0, 1], ℝ)`. -/
local instance instMulPosMonoExamplesC01 : MulPosMono C(Icc (0 : ℝ) 1, ℝ) where
  mul_le_mul_of_nonneg_right _ ha _ _ hbc t := mul_le_mul_of_nonneg_right (hbc t) (ha t)

private theorem satFun_abs_sub_le (x y : ℝ) :
    |satFun x - satFun y| ≤ (1 / 4 : ℝ) * |x - y| := by
  rcases le_total y x with hxy | hyx
  · obtain ⟨h0, hup⟩ := satFun_lip hxy
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 hxy)]
    exact hup.trans (div_le_self (by linarith) (by linarith))
  · obtain ⟨h0, hup⟩ := satFun_lip hyx
    rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hyx)]
    exact hup.trans (div_le_self (by linarith) (by linarith))

private theorem isBounded_image_of_norm_le
    {f : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ)} {S : Set C(Icc (0 : ℝ) 1, ℝ)} {M : ℝ}
    (hM : ∀ x ∈ S, ‖f x‖ ≤ M) : IsBounded (f '' S) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall, dist_zero_right]
  exact hM x hx

private theorem smul_mono {c : ℝ} (hc : 0 ≤ c) :
    Monotone fun x : C(Icc (0 : ℝ) 1, ℝ) ↦ c • x :=
  fun _ _ hxy t ↦ mul_le_mul_of_nonneg_left (hxy t) hc

private theorem smul_norm_le {c M : ℝ} {x : C(Icc (0 : ℝ) 1, ℝ)} (hc : 0 ≤ c) (hx : ‖x‖ ≤ M) :
    ‖c • x‖ ≤ c * M := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hx hc

private theorem smul_lip {c : ℝ} (hc : 0 ≤ c) (S : Set C(Icc (0 : ℝ) 1, ℝ)) :
    IsPartiallyDLipschitzOn (fun r ↦ c * r) (fun x : C(Icc (0 : ℝ) 1, ℝ) ↦ c • x) S :=
  ⟨isDFunction_const_mul_id hc, fun x _ y _ _ ↦ by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]⟩

private theorem norm_one_c01_le : ‖(1 : C(Icc (0 : ℝ) 1, ℝ))‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).2 fun _ ↦ by simp

private theorem has_common_upper_bound_c01 (x y : C(Icc (0 : ℝ) 1, ℝ)) :
    (∃ u : C(Icc (0 : ℝ) 1, ℝ), x ≤ u ∧ y ≤ u) ∨
      (∃ l : C(Icc (0 : ℝ) 1, ℝ), l ≤ x ∧ l ≤ y) :=
  Or.inl ⟨⟨fun t ↦ max (x t) (y t), x.continuous.max y.continuous⟩,
    ContinuousMap.le_def.2 fun _ ↦ le_max_left _ _,
    ContinuousMap.le_def.2 fun _ ↦ le_max_right _ _⟩

/-- Nonlinear monotone Nemytskii saturation operator `(satOp x) t = satFun (x t)` on
`C([0, 1], ℝ)`. -/
noncomputable def satOp (x : C(Icc (0 : ℝ) 1, ℝ)) : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ satFun (x t), by
    unfold satFun
    refine continuous_const.mul ((x.continuous.max continuous_const).div
      (continuous_const.add (x.continuous.max continuous_const)) fun t ↦ ?_)
    have : 0 ≤ max (x t) 0 := le_max_right (x t) 0
    linarith⟩

/-- Evaluation formula for `satOp`. -/
theorem satOp_apply (x : C(Icc (0 : ℝ) 1, ℝ)) (t : Icc (0 : ℝ) 1) :
    satOp x t = satFun (x t) := by rfl

private theorem satOp_nonneg (x : C(Icc (0 : ℝ) 1, ℝ)) : 0 ≤ satOp x :=
  ContinuousMap.le_def.2 fun t ↦ satFun_nonneg (x t)

private theorem satOp_mono : Monotone satOp := fun _ _ hxy ↦
  ContinuousMap.le_def.2 fun t ↦ sub_nonneg.1 (satFun_lip (ContinuousMap.le_def.1 hxy t)).1

private theorem satOp_norm_le (x : C(Icc (0 : ℝ) 1, ℝ)) : ‖satOp x‖ ≤ 1 / 4 :=
  (ContinuousMap.norm_le _ (by norm_num)).2 fun t ↦ by
    rw [Real.norm_eq_abs, satOp_apply, abs_of_nonneg (satFun_nonneg _)]
    exact satFun_le_quarter _

private theorem satOp_bdd : IsBounded (satOp '' univ) :=
  isBounded_image_of_norm_le fun x _ ↦ satOp_norm_le x

private theorem satOp_pbdd (S : Set C(Icc (0 : ℝ) 1, ℝ)) : IsPartiallyBoundedOn satOp S :=
  fun _ _ _ ↦ satOp_bdd.subset (image_mono (subset_univ _))

private theorem satOp_lip :
    IsPartiallyDLipschitzOn (fun r ↦ (1 / 4 : ℝ) * r / (1 + r)) satOp univ := by
  have hψ : IsDFunction (fun r ↦ (1 / 4 : ℝ) * r / (1 + r)) :=
    isDFunction_rat (by norm_num) zero_lt_one
  refine ⟨hψ, fun x _ y _ hcomp ↦ ?_⟩
  have hle_case : ∀ a b : C(Icc (0 : ℝ) 1, ℝ), b ≤ a →
      ‖satOp a - satOp b‖ ≤ (1 / 4 : ℝ) * ‖a - b‖ / (1 + ‖a - b‖) := by
    intro a b hba
    refine (ContinuousMap.norm_le _ (hψ.nonneg (norm_nonneg _))).2 fun t ↦ ?_
    have hbat : b t ≤ a t := ContinuousMap.le_def.1 hba t
    obtain ⟨h0, hup⟩ := satFun_lip hbat
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, satOp_apply, satOp_apply, abs_of_nonneg h0]
    have hpt : a t - b t ≤ ‖a - b‖ := by
      have h1 := (a - b).norm_coe_le_norm t
      rw [Real.norm_eq_abs, ContinuousMap.sub_apply, abs_of_nonneg (sub_nonneg.2 hbat)] at h1
      exact h1
    exact hup.trans (hψ.monotoneOn (sub_nonneg.2 hbat) (norm_nonneg _) hpt)
  rcases hcomp with hxy | hyx
  · rw [norm_sub_rev (satOp x) (satOp y), norm_sub_rev x y]
    exact hle_case y x hxy
  · exact hle_case x y hyx

private theorem satOp_continuous : Continuous satOp := by
  have hlip : LipschitzWith (1 / 4 : ℝ≥0) satOp := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, satOp_apply, satOp_apply]
    have hpt := (x - y).norm_coe_le_norm t
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply] at hpt
    exact (satFun_abs_sub_le (x t) (y t)).trans (by push_cast; linarith)
  exact hlip.continuous

private theorem satOp_one_ne_zero : satOp 1 ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨1, right_mem_Icc.2 zero_le_one⟩) h
  simp only [satOp_apply, ContinuousMap.one_apply, ContinuousMap.zero_apply, satFun] at h0
  norm_num at h0

private theorem volterra_lipschitz_in_t (x : C(Icc (0 : ℝ) 1, ℝ)) :
    LipschitzWith (1 / 16 : ℝ≥0) fun t : Icc (0 : ℝ) 1 ↦
      (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..t.1, satFun (extendIcc zero_le_one x s) := by
  have hf_cont : Continuous fun s : ℝ ↦ satFun (extendIcc zero_le_one x s) :=
    satFun_continuous.comp (continuous_extendIcc zero_le_one x)
  rw [lipschitzWith_iff_dist_le_mul]
  intro t₁ t₂
  rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf_cont.intervalIntegrable 0 t₂.1) (hf_cont.intervalIntegrable t₂.1 t₁.1)
  have hsub : (1 / 4 : ℝ) * (∫ s in (0 : ℝ)..t₁.1, satFun (extendIcc zero_le_one x s)) -
      (1 / 4 : ℝ) * (∫ s in (0 : ℝ)..t₂.1, satFun (extendIcc zero_le_one x s)) =
      (1 / 4 : ℝ) * ∫ s in t₂.1..t₁.1, satFun (extendIcc zero_le_one x s) := by linarith
  rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hint : |∫ s in t₂.1..t₁.1, satFun (extendIcc zero_le_one x s)| ≤
      (1 / 4 : ℝ) * |t₁.1 - t₂.1| := by
    have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₂.1) (b := t₁.1)
      (C := (1 / 4 : ℝ)) (f := fun s ↦ satFun (extendIcc zero_le_one x s)) fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (satFun_nonneg _)]; exact satFun_le_quarter _
    simpa only [Real.norm_eq_abs] using h0
  push_cast; linarith

/-- Nonlinear monotone compact Volterra integral operator on `C([0, 1], ℝ)` defined by
`(volterraOp x) t = (1 / 4) * ∫ s in 0..t, satFun (x s)`. -/
noncomputable def volterraOp (x : C(Icc (0 : ℝ) 1, ℝ)) : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..t.1, satFun (extendIcc zero_le_one x s), by
    have hsat_cont : Continuous satFun := by
      unfold satFun
      refine continuous_const.mul ((continuous_id.max continuous_const).div
        (continuous_const.add (continuous_id.max continuous_const)) fun r ↦ by
          linarith [le_max_right r 0])
    have hf_cont : Continuous fun s : ℝ ↦ satFun (extendIcc zero_le_one x s) :=
      hsat_cont.comp (continuous_extendIcc zero_le_one x)
    exact continuous_const.mul ((intervalIntegral.continuous_primitive
      (fun a b ↦ hf_cont.intervalIntegrable a b) 0).comp continuous_subtype_val)⟩

/-- Evaluation formula for `volterraOp`. -/
theorem volterraOp_apply (x : C(Icc (0 : ℝ) 1, ℝ)) (t : Icc (0 : ℝ) 1) :
    volterraOp x t = (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..t.1, satFun (extendIcc zero_le_one x s) := by
  rfl

private theorem volterraOp_apply_zero (x : C(Icc (0 : ℝ) 1, ℝ)) :
    volterraOp x ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by rw [volterraOp_apply]; simp

private theorem volterraOp_nonneg (x : C(Icc (0 : ℝ) 1, ℝ)) : 0 ≤ volterraOp x :=
  ContinuousMap.le_def.2 fun t ↦ by
    rw [ContinuousMap.zero_apply, volterraOp_apply]
    exact mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg t.2.1 fun _ _ ↦ satFun_nonneg _)

private theorem volterraOp_pos (S : Set C(Icc (0 : ℝ) 1, ℝ)) : IsPositiveOperatorOn volterraOp S :=
  fun x _ ↦ volterraOp_nonneg x

private theorem volterraOp_mono : Monotone volterraOp := fun x y hxy ↦
  ContinuousMap.le_def.2 fun t ↦ by
    rw [volterraOp_apply, volterraOp_apply]
    have hfx : Continuous fun s : ℝ ↦ satFun (extendIcc zero_le_one x s) :=
      satFun_continuous.comp (continuous_extendIcc zero_le_one x)
    have hfy : Continuous fun s : ℝ ↦ satFun (extendIcc zero_le_one y s) :=
      satFun_continuous.comp (continuous_extendIcc zero_le_one y)
    refine mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on t.2.1 (hfx.intervalIntegrable 0 t.1)
        (hfy.intervalIntegrable 0 t.1) fun s _ ↦ ?_) (by norm_num)
    exact sub_nonneg.1 (satFun_lip (ContinuousMap.le_def.1 hxy (Set.projIcc 0 1 zero_le_one s))).1

private theorem volterraOp_norm_le (x : C(Icc (0 : ℝ) 1, ℝ)) : ‖volterraOp x‖ ≤ 1 / 16 := by
  refine (ContinuousMap.norm_le _ (by norm_num)).2 fun t ↦ ?_
  have hlip := (lipschitzWith_iff_dist_le_mul.1 (volterra_lipschitz_in_t x))
    t ⟨0, left_mem_Icc.2 zero_le_one⟩
  have h0 : volterraOp x ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := volterraOp_apply_zero x
  change |volterraOp x t| ≤ 1 / 16
  have hdist : |volterraOp x t| =
      dist (volterraOp x t) (volterraOp x ⟨0, left_mem_Icc.2 zero_le_one⟩) := by
    rw [h0, Real.dist_eq, sub_zero]
  rw [hdist]
  have ht_dist : dist t ⟨0, left_mem_Icc.2 zero_le_one⟩ ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
  have hle : dist (volterraOp x t) (volterraOp x ⟨0, left_mem_Icc.2 zero_le_one⟩) ≤
      (1 / 16 : ℝ) * dist t ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
    simpa only [volterraOp_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hlip
  linarith

private theorem volterraOp_bdd (S : Set C(Icc (0 : ℝ) 1, ℝ)) : IsBounded (volterraOp '' S) :=
  isBounded_image_of_norm_le fun x _ ↦ volterraOp_norm_le x

private theorem volterraOp_setNorm_le {S : Set C(Icc (0 : ℝ) 1, ℝ)} (hS : S.Nonempty) :
    setNorm (volterraOp '' S) ≤ 1 / 16 :=
  setNorm_le_of_forall (hS.image volterraOp) fun _ ⟨x, _, hx⟩ ↦ hx ▸ volterraOp_norm_le x

private theorem volterraOp_dist_le (x y : C(Icc (0 : ℝ) 1, ℝ)) :
    ‖volterraOp x - volterraOp y‖ ≤ (1 / 16 : ℝ) * ‖x - y‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
  have hfx : Continuous fun s : ℝ ↦ satFun (extendIcc zero_le_one x s) :=
    satFun_continuous.comp (continuous_extendIcc zero_le_one x)
  have hfy : Continuous fun s : ℝ ↦ satFun (extendIcc zero_le_one y s) :=
    satFun_continuous.comp (continuous_extendIcc zero_le_one y)
  rw [Real.norm_eq_abs, ContinuousMap.sub_apply, volterraOp_apply, volterraOp_apply, ← mul_sub,
    ← intervalIntegral.integral_sub (hfx.intervalIntegrable 0 t.1) (hfy.intervalIntegrable 0 t.1),
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hint : |∫ s in (0 : ℝ)..t.1,
      (satFun (extendIcc zero_le_one x s) - satFun (extendIcc zero_le_one y s))| ≤
      ((1 / 4 : ℝ) * ‖x - y‖) * |t.1 - 0| := by
    have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t.1)
      (C := (1 / 4 : ℝ) * ‖x - y‖)
      (f := fun s ↦ satFun (extendIcc zero_le_one x s) - satFun (extendIcc zero_le_one y s))
      fun s _ ↦ by
        rw [Real.norm_eq_abs]
        have hpt := (x - y).norm_coe_le_norm (Set.projIcc 0 1 zero_le_one s)
        rw [Real.norm_eq_abs, ContinuousMap.sub_apply] at hpt
        exact (satFun_abs_sub_le _ _).trans (mul_le_mul_of_nonneg_left hpt (by norm_num))
    simpa only [Real.norm_eq_abs] using h0
  have ht_le : |t.1 - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
  have hmul : ((1 / 4 : ℝ) * ‖x - y‖) * |t.1 - 0| ≤ (1 / 4 : ℝ) * ‖x - y‖ :=
    mul_le_of_le_one_right (by positivity) ht_le
  linarith

private theorem volterraOp_continuous : Continuous volterraOp := by
  have hlip : LipschitzWith (1 / 16 : ℝ≥0) volterraOp := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using volterraOp_dist_le x y
  exact hlip.continuous

private theorem volterraOp_lip (S : Set C(Icc (0 : ℝ) 1, ℝ)) :
    IsPartiallyDLipschitzOn (fun r ↦ (1 / 16 : ℝ) * r) volterraOp S :=
  ⟨isDFunction_const_mul_id (by norm_num), fun x _ y _ _ ↦ volterraOp_dist_le x y⟩

private theorem volterraOp_pcomp (S : Set C(Icc (0 : ℝ) 1, ℝ)) :
    IsPartiallyCompactOn volterraOp S := by
  set K : Set C(Icc (0 : ℝ) 1, ℝ) :=
    {f : C(Icc (0 : ℝ) 1, ℝ) |
      LipschitzWith (1 / 16 : ℝ≥0) f ∧ f ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0}
  have hK_comp : IsCompact K :=
    TauCeti.isCompact_setOf_lipschitzWith_apply_eq (1 / 16 : ℝ≥0)
      (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) 0
  intro C _ _
  have hsub : volterraOp '' C ⊆ K := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨volterra_lipschitz_in_t x, volterraOp_apply_zero x⟩
  exact hK_comp.of_isClosed_subset isClosed_closure (closure_minimal hsub hK_comp.isClosed)

private theorem volterraOp_pcc (S : Set C(Icc (0 : ℝ) 1, ℝ)) :
    IsPartiallyCompletelyContinuousOn volterraOp S :=
  ⟨isPartiallyContinuousOn_of_continuousOn volterraOp_continuous.continuousOn,
    (volterraOp_pcomp S).isPartiallyTotallyBoundedOn⟩

private theorem volterraOp_pbdd (S : Set C(Icc (0 : ℝ) 1, ℝ)) :
    IsPartiallyBoundedOn volterraOp S :=
  fun _ hCS _ ↦ (volterraOp_bdd S).subset (image_mono hCS)

private theorem volterraOp_one_ne_zero : volterraOp 1 ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨1, right_mem_Icc.2 zero_le_one⟩) h
  have hval : volterraOp 1 ⟨1, right_mem_Icc.2 zero_le_one⟩ = 1 / 32 := by
    rw [volterraOp_apply]
    have hconst : ∀ s : ℝ, satFun (extendIcc zero_le_one (1 : C(Icc (0 : ℝ) 1, ℝ)) s) =
        (1 / 8 : ℝ) := fun _ ↦ by change satFun (1 : ℝ) = 1 / 8; unfold satFun; norm_num
    simp_rw [hconst]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [hval, ContinuousMap.zero_apply] at h0
  norm_num at h0

private noncomputable abbrev halfOp : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) :=
  fun y ↦ (1 / 2 : ℝ) • y

private theorem halfOp_mono : Monotone halfOp := smul_mono (by norm_num)

private theorem halfOp_contracting : ContractingWith (1 / 2 : ℝ≥0) halfOp := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.2 fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(1 / 2 : ℝ) • x - (1 / 2 : ℝ) • y‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  push_cast
  exact le_rfl

private theorem oneSubInv_halfOp_spec (z : C(Icc (0 : ℝ) 1, ℝ)) :
    (2 : ℝ) • z - halfOp ((2 : ℝ) • z) = z := by
  ext t; change (2 : ℝ) * z t - (1 / 2 : ℝ) * ((2 : ℝ) * z t) = z t; ring

private theorem oneSubInvOfContracting_halfOp :
    oneSubInvOfContracting halfOp_contracting = fun z ↦ (2 : ℝ) • z := by
  ext z t
  have h := oneSubInvOfContracting_left_inv halfOp_contracting ((2 : ℝ) • z)
  rw [oneSubInv_halfOp_spec z] at h
  exact congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f t) h

private theorem smul_quarter_add_satOp_pos :
    IsPositiveOperatorOn (fun y : C(Icc (0 : ℝ) 1, ℝ) ↦ (1 / 4 : ℝ) • (1 + satOp y)) univ :=
  fun y _ t ↦ by change 0 ≤ (1 / 4 : ℝ) * (1 + satFun (y t)); linarith [satFun_nonneg (y t)]

private theorem smul_quarter_add_satOp_mono :
    Monotone (fun y : C(Icc (0 : ℝ) 1, ℝ) ↦ (1 / 4 : ℝ) • (1 + satOp y)) :=
  fun _ _ hxy t ↦ mul_le_mul_of_nonneg_left (add_le_add le_rfl (satOp_mono hxy t)) (by norm_num)

private theorem smul_quarter_add_satOp_norm_le (y : C(Icc (0 : ℝ) 1, ℝ)) :
    ‖(1 / 4 : ℝ) • (1 + satOp y)‖ ≤ 5 / 16 := by
  have h1 : ‖(1 : C(Icc (0 : ℝ) 1, ℝ)) + satOp y‖ ≤ 5 / 4 :=
    (norm_add_le _ _).trans (by linarith [norm_one_c01_le, satOp_norm_le y])
  exact (smul_norm_le (by norm_num) h1).trans (by norm_num)

private theorem smul_quarter_add_satOp_lip :
    IsPartiallyDLipschitzOn (fun r ↦ (1 / 16 : ℝ) * r / (1 + r))
      (fun y : C(Icc (0 : ℝ) 1, ℝ) ↦ (1 / 4 : ℝ) • (1 + satOp y)) univ := by
  refine ⟨isDFunction_rat (by norm_num) zero_lt_one, fun x _ y _ hcomp ↦ ?_⟩
  have hsub : (1 / 4 : ℝ) • (1 + satOp x) - (1 / 4 : ℝ) • (1 + satOp y) =
      (1 / 4 : ℝ) • (satOp x - satOp y) := by
    ext t
    change (1 / 4 : ℝ) * (1 + satFun (x t)) - (1 / 4 : ℝ) * (1 + satFun (y t)) =
      (1 / 4 : ℝ) * (satFun (x t) - satFun (y t))
    ring
  rw [hsub]
  have hsat := satOp_lip.2 x (mem_univ _) y (mem_univ _) hcomp
  exact (smul_norm_le (by norm_num) hsat).trans (by ring_nf; exact le_rfl)

private theorem smul_quarter_add_satOp_pcont :
    IsPartiallyContinuousOn (fun y : C(Icc (0 : ℝ) 1, ℝ) ↦ (1 / 4 : ℝ) • (1 + satOp y)) univ :=
  isPartiallyContinuousOn_of_continuousOn
    ((continuous_const.add satOp_continuous).const_smul (1 / 4 : ℝ)).continuousOn

/-- Unconditional joint-hypothesis witness on the infinite-dimensional partially ordered Banach
algebra `C([0, 1], ℝ)` instantiating all three Section 2 fixed-point theorems:
- Theorem 2.1 (`existsUnique_fixedPoint_of_isPartiallyDContraction`) on the nonlinear saturation
  operator `satOp`;
- Theorem 2.2 (`exists_fixedPoint_of_isPartiallyCompact`) on the compact nonlinear Volterra
  operator `volterraOp`;
- Theorem 2.3 (`exists_fixedPoint_of_isPartiallyDSetContraction`) on the nonlinear hybrid sum
  `fun x ↦ satOp x + volterraOp x`. -/
theorem witness_section2_theorems :
    (satOp 1 ≠ 0 ∧
      IsPartiallyDContractionOn (fun r ↦ (1 / 4 : ℝ) * r / (1 + r)) satOp univ ∧
      ∃! xStar : C(Icc (0 : ℝ) 1, ℝ), xStar ∈ (univ : Set C(Icc (0 : ℝ) 1, ℝ)) ∧
        satOp xStar = xStar) ∧
    (volterraOp 1 ≠ 0 ∧
      IsPartiallyCompactOn volterraOp univ ∧
      ∃ xStar ∈ (univ : Set C(Icc (0 : ℝ) 1, ℝ)), volterraOp xStar = xStar) ∧
    (IsPartiallyDSetContractionOn (fun r ↦ (1 / 4 : ℝ) * r / (1 + r))
        (fun x ↦ satOp x + volterraOp x) univ ∧
      ∃ xStar ∈ (univ : Set C(Icc (0 : ℝ) 1, ℝ)),
        satOp xStar + volterraOp xStar = xStar ∧
        Tendsto (fun n ↦ ((fun x ↦ satOp x + volterraOp x)^[n]) 0) atTop (nhds xStar)) := by
  let ψ : ℝ → ℝ := fun r ↦ (1 / 4 : ℝ) * r / (1 + r)
  have hψ_lt : ∀ r > 0, ψ r < r := fun r hr ↦ by
    dsimp [ψ]; rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hsat_con : IsPartiallyDContractionOn ψ satOp univ := ⟨satOp_lip, hψ_lt⟩
  have hthm21 : ∃! xStar : C(Icc (0 : ℝ) 1, ℝ),
      xStar ∈ (univ : Set C(Icc (0 : ℝ) 1, ℝ)) ∧ satOp xStar = xStar :=
    existsUnique_fixedPoint_of_isPartiallyDContraction
      (mapsTo_univ satOp univ) (satOp_mono.monotoneOn univ)
      (isOrbitallyCompleteOn_of_mapsTo_isClosed isClosed_univ (mapsTo_univ satOp univ))
      hsat_con (Or.inr OrderClosedTopology.isOrderRegular)
      (fun x _ y _ ↦ by
        rcases has_common_upper_bound_c01 x y with ⟨u, hxu, hyu⟩ | ⟨l, hlx, hly⟩
        · exact Or.inl ⟨u, mem_univ _, hxu, hyu⟩
        · exact Or.inr ⟨l, mem_univ _, hlx, hly⟩)
      (mem_univ (0 : C(Icc (0 : ℝ) 1, ℝ))) (Or.inl (satOp_nonneg 0))
  have hthm22 : ∃ xStar ∈ (univ : Set C(Icc (0 : ℝ) 1, ℝ)), volterraOp xStar = xStar :=
    exists_fixedPoint_of_isPartiallyCompact isClosed_univ (mapsTo_univ volterraOp univ)
      (volterraOp_mono.monotoneOn univ) (volterraOp_pcomp univ)
      volterraOp_continuous.continuousOn (isOrderNormCompatible_continuousMap.on univ)
      (mem_univ (0 : C(Icc (0 : ℝ) 1, ℝ))) (Or.inl (volterraOp_nonneg 0))
  let F : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun x ↦ satOp x + volterraOp x
  have hF_mono : Monotone F := fun _ _ hxy ↦ add_le_add (satOp_mono hxy) (volterraOp_mono hxy)
  have hF_pcont : IsPartiallyContinuousOn F univ :=
    isPartiallyContinuousOn_of_continuousOn
      (satOp_continuous.add volterraOp_continuous).continuousOn
  have hF_bdd : IsBounded (F '' univ) := isBounded_image_of_norm_le (M := 5 / 16) fun x _ ↦
    (norm_add_le _ _).trans (by linarith [satOp_norm_le x, volterraOp_norm_le x])
  have hF_pbdd : IsPartiallyBoundedOn F univ :=
    fun _ _ _ ↦ hF_bdd.subset (image_mono (subset_univ _))
  have hF_setcon : IsPartiallyDSetContractionOn ψ F univ := by
    refine ⟨⟨satOp_lip.1, hF_mono.monotoneOn univ, fun C _ hC hCbdd ↦
      ⟨hF_pbdd C (subset_univ _) hC, ?_⟩⟩, hψ_lt⟩
    have hsub : F '' C ⊆ satOp '' C + volterraOp '' C := by
      rintro _ ⟨x, hx, rfl⟩; exact ⟨satOp x, ⟨x, hx, rfl⟩, volterraOp x, ⟨x, hx, rfl⟩, rfl⟩
    have hA_bdd : IsBounded (satOp '' C) := satOp_bdd.subset (image_mono (subset_univ _))
    have hV_bdd : IsBounded (volterraOp '' C) :=
      (volterraOp_bdd univ).subset (image_mono (subset_univ _))
    have hsum_bdd : IsBounded (satOp '' C + volterraOp '' C) :=
      (Metric.isBounded_iff_subset_closedBall 0).2 ⟨5 / 16, by
        rintro _ ⟨_, ⟨x, _, rfl⟩, _, ⟨y, _, rfl⟩, rfl⟩
        rw [mem_closedBall, dist_zero_right]
        exact (norm_add_le _ _).trans (by linarith [satOp_norm_le x, volterraOp_norm_le y])⟩
    have hV_alpha : kuratowskiMeasure (volterraOp '' C) = 0 :=
      (kuratowskiMeasure_eq_zero_iff_isCompact_closure hV_bdd).2
        (volterraOp_pcomp univ C (subset_univ _) hC)
    have hA_alpha : kuratowskiMeasure (satOp '' C) ≤ ψ (kuratowskiMeasure C) :=
      kuratowskiMeasure_image_le_of_isPartiallyDLipschitzOn satOp_lip (subset_univ _) hC hCbdd
    exact ((kuratowskiMeasure_mono hsub hsum_bdd).trans
      (kuratowskiMeasure_add_le hA_bdd hV_bdd)).trans (by rw [hV_alpha, add_zero]; exact hA_alpha)
  have hthm23 : ∃ xStar ∈ (univ : Set C(Icc (0 : ℝ) 1, ℝ)),
      F xStar = xStar ∧ Tendsto (fun n ↦ (F^[n]) 0) atTop (nhds xStar) := by
    obtain ⟨xStar, hxStarS, hxStarFix, _, hxStarLim⟩ :=
      exists_fixedPoint_of_isPartiallyDSetContraction isClosed_univ
        OrderClosedTopology.isOrderRegular (isOrderNormCompatible_continuousMap.on univ)
        (mapsTo_univ F univ) (hF_mono.monotoneOn univ) hF_pcont hF_pbdd hF_setcon
        (mem_univ (0 : C(Icc (0 : ℝ) 1, ℝ)))
        (Or.inl (add_nonneg (satOp_nonneg 0) (volterraOp_nonneg 0)))
    exact ⟨xStar, hxStarS, hxStarFix, hxStarLim⟩
  exact ⟨⟨satOp_one_ne_zero, hsat_con, hthm21⟩,
    ⟨volterraOp_one_ne_zero, volterraOp_pcomp univ, hthm22⟩, ⟨hF_setcon, hthm23⟩⟩

/-- Unconditional joint-hypothesis witness on the closed ball `S = closedBall 0 2 ⊆ C([0, 1], ℝ)`
instantiating both Section 3 hybrid fixed-point theorems:
- Theorem 3.1 (`exists_fixedPoint_mul_add_of_partiallyCompact`) with `A x = 1 + satOp x`,
  `B = volterraOp`, and `C = satOp`;
- Theorem 3.2 (`exists_fixedPoint_mul_add_of_inverse`) with `A x = (1 / 4) • 1`,
  `B = volterraOp`, `C x = (1 / 4) • x`, and explicit quotient inverse `invOp z = (1 / 3) • z`. -/
theorem witness_section3_theorems :
    let S : Set C(Icc (0 : ℝ) 1, ℝ) := closedBall 0 2
    (IsPartiallyCompactOn volterraOp S ∧
      ∃ xStar ∈ S, xStar = (1 + satOp xStar) * volterraOp xStar + satOp xStar) ∧
    (IsPartiallyCompletelyContinuousOn volterraOp S ∧
      ∃ xStar ∈ S,
        xStar = ((1 / 4 : ℝ) • (1 : C(Icc (0 : ℝ) 1, ℝ))) * volterraOp xStar +
          (1 / 4 : ℝ) • xStar) := by
  intro S
  have hS_closed : IsClosed S := isClosed_closedBall
  have hS_pbdd : IsPartiallyBoundedSet S := fun _ hCS _ ↦ isBounded_closedBall.subset hCS
  have h0S : (0 : C(Icc (0 : ℝ) 1, ℝ)) ∈ S := mem_closedBall_self (by norm_num)
  have hV_setNorm : setNorm (volterraOp '' S) ≤ 1 / 16 := volterraOp_setNorm_le ⟨0, h0S⟩
  have hthm31 : ∃ xStar ∈ S, xStar = (1 + satOp xStar) * volterraOp xStar + satOp xStar := by
    let A : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun x ↦ 1 + satOp x
    have hA_pos : IsPositiveOperatorOn A univ :=
      fun x _ t ↦ by change 0 ≤ 1 + satFun (x t); linarith [satFun_nonneg (x t)]
    have hA_mono : Monotone A := fun _ _ hxy ↦ add_le_add le_rfl (satOp_mono hxy)
    have hA_lip : IsPartiallyDLipschitzOn (fun r ↦ (1 / 4 : ℝ) * r / (1 + r)) A univ := by
      refine ⟨satOp_lip.1, fun x _ y _ hcomp ↦ ?_⟩
      have hsub : A x - A y = satOp x - satOp y := by dsimp [A]; abel
      rw [hsub]; exact satOp_lip.2 x (mem_univ _) y (mem_univ _) hcomp
    refine exists_fixedPoint_mul_add_of_partiallyCompact hS_closed hS_pbdd
      OrderClosedTopology.isOrderRegular (isOrderNormCompatible_continuousMap.on S)
      hA_pos (volterraOp_pos S) hA_mono (volterraOp_mono.monotoneOn S) satOp_mono
      hA_lip satOp_lip volterraOp_continuous.continuousOn (volterraOp_pcomp S) (volterraOp_bdd S)
      ⟨0, h0S, Or.inl fun y hy ↦
        add_nonneg (mul_nonneg (hA_pos (mem_univ _)) (volterraOp_pos S hy)) (satOp_nonneg 0)⟩
      (fun x _ y _ ↦ ?_) has_common_upper_bound_c01 (fun r hr ↦ ?_)
    · rw [mem_closedBall, dist_zero_right]
      have hAx : ‖A x‖ ≤ 5 / 4 :=
        (norm_add_le _ _).trans (by linarith [norm_one_c01_le, satOp_norm_le x])
      have hmul : ‖A x * volterraOp y‖ ≤ (5 / 4 : ℝ) * (1 / 16) :=
        (norm_mul_le _ _).trans
          (mul_le_mul hAx (volterraOp_norm_le y) (norm_nonneg _) (by norm_num))
      exact (norm_add_le _ _).trans (by linarith [satOp_norm_le x])
    · have hrat : (1 / 4 : ℝ) * r / (1 + r) ≤ (1 / 4 : ℝ) * r :=
        div_le_self (by linarith) (by linarith)
      have hmul : setNorm (volterraOp '' S) * ((1 / 4 : ℝ) * r / (1 + r)) ≤
          (1 / 16 : ℝ) * ((1 / 4 : ℝ) * r) :=
        mul_le_mul hV_setNorm hrat (div_nonneg (by linarith) (by linarith)) (by norm_num)
      linarith
  have hthm32 : ∃ xStar ∈ S,
      xStar = ((1 / 4 : ℝ) • (1 : C(Icc (0 : ℝ) 1, ℝ))) * volterraOp xStar +
        (1 / 4 : ℝ) • xStar := by
    let A : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun _ ↦ (1 / 4 : ℝ) • 1
    let C : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun x ↦ (1 / 4 : ℝ) • x
    let invOp : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun z ↦ (1 / 3 : ℝ) • z
    have hA_lip : IsPartiallyDLipschitzOn (fun r ↦ (0 : ℝ) * r) A S :=
      ⟨isDFunction_const_mul_id le_rfl, fun _ _ _ _ _ ↦ by simp [A]⟩
    refine exists_fixedPoint_mul_add_of_inverse (invOp := invOp) hS_closed hS_pbdd
      OrderClosedTopology.isOrderRegular (isOrderNormCompatible_continuousMap.on S)
      (volterraOp_pos S) (fun _ _ _ _ _ ↦ le_rfl) (volterraOp_mono.monotoneOn S)
      ((smul_mono (by norm_num)).monotoneOn S) hA_lip (smul_lip (by norm_num) S)
      (volterraOp_pcc S) (volterraOp_bdd S)
      (fun z hz ↦ ?_) ((smul_mono (by norm_num)).monotoneOn _)
      (fun z _ ↦ ?_) (fun z _ x _ hsol ↦ ?_)
      ⟨0, h0S, Or.inl ?_⟩ (fun x hx y _ ↦ ?_) (fun r hr ↦ by linarith)
    · rcases hz with ⟨y, _, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      exact (smul_norm_le (by norm_num) (volterraOp_norm_le y)).trans (by norm_num)
    · ext t
      change ((1 / 4 : ℝ) * 1) * z t + (1 / 4 : ℝ) * ((1 / 3 : ℝ) * z t) = (1 / 3 : ℝ) * z t
      ring
    · ext t
      have ht := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f t) hsol
      change ((1 / 4 : ℝ) * 1) * z t + (1 / 4 : ℝ) * x t = x t at ht
      change x t = (1 / 3 : ℝ) * z t; linarith
    · refine ContinuousMap.le_def.2 fun t ↦ ?_
      change (0 : ℝ) ≤ ((1 / 4 : ℝ) * 1) * volterraOp 0 t + (1 / 4 : ℝ) * 0
      have hv0 : 0 ≤ volterraOp 0 t := ContinuousMap.le_def.1 (volterraOp_nonneg 0) t; linarith
    · rw [mem_closedBall, dist_zero_right] at hx ⊢
      have hA_norm : ‖(1 / 4 : ℝ) • (1 : C(Icc (0 : ℝ) 1, ℝ))‖ ≤ 1 / 4 :=
        (smul_norm_le (by norm_num) norm_one_c01_le).trans (by norm_num)
      have hmul : ‖((1 / 4 : ℝ) • (1 : C(Icc (0 : ℝ) 1, ℝ))) * volterraOp y‖ ≤
          (1 / 4 : ℝ) * (1 / 16) :=
        (norm_mul_le _ _).trans
          (mul_le_mul hA_norm (volterraOp_norm_le y) (norm_nonneg _) (by norm_num))
      have hCx : ‖(1 / 4 : ℝ) • x‖ ≤ 1 / 2 :=
        (smul_norm_le (by norm_num) hx).trans (by norm_num)
      exact (norm_add_le _ _).trans (by linarith)
  exact ⟨⟨volterraOp_pcomp S, hthm31⟩, ⟨volterraOp_pcc S, hthm32⟩⟩

/-- Unconditional joint-hypothesis witness on `C([0, 1], ℝ)` instantiating all six Section 4
fixed-point theorems and corollaries:
- Theorem 4.1 (`exists_fixedPoint_blockMatrix_of_compact`);
- Corollary 4.1 (`exists_fixedPoint_blockMatrix_of_contraction`);
- Corollary 4.2 (`exists_fixedPoint_add_mul_of_partiallyCompact`);
- Theorem 4.2 (`exists_fixedPoint_blockMatrix_of_inverse`);
- Corollary 4.3 (`exists_fixedPoint_blockMatrix_of_inverse_contraction`);
- Corollary 4.4 (`exists_fixedPoint_blockMatrix_of_inverse_contraction_prod`). -/
theorem witness_section4_theorems :
    let S : Set C(Icc (0 : ℝ) 1, ℝ) := closedBall 0 2
    let B₁ : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun y ↦ (1 / 4 : ℝ) • (1 + satOp y)
    let A₂ : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun x ↦ (1 / 4 : ℝ) • x
    let B₂ : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun _ ↦ (1 / 4 : ℝ) • 1
    let D : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun y ↦ (1 / 2 : ℝ) • y
    (IsPartiallyCompactOn volterraOp univ ∧
      ∃ p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
        IsBlockMatrixFixedPt satOp B₁ B₁ volterraOp D p) ∧
    (ContractingWith (1 / 2 : ℝ≥0) D ∧
      ∃ p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
        IsBlockMatrixFixedPt satOp B₁ B₁ volterraOp D p) ∧
    (∃ xStar : C(Icc (0 : ℝ) 1, ℝ), xStar = satOp xStar + B₁ xStar * volterraOp xStar) ∧
    ((∀ z : C(Icc (0 : ℝ) 1, ℝ), (2 : ℝ) • z - D ((2 : ℝ) • z) = z) ∧
      ∃ p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
        p.1 ∈ S ∧ p.2 ∈ S ∧ IsBlockMatrixFixedPt A₂ B₂ B₁ volterraOp D p) ∧
    (ContractingWith (1 / 2 : ℝ≥0) D ∧
      ∃ p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
        p.1 ∈ S ∧ p.2 ∈ S ∧ IsBlockMatrixFixedPt A₂ B₂ B₁ volterraOp D p) ∧
    (IsPartiallyCompletelyContinuousOn volterraOp univ ∧
      ∃ p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
        p.1 ∈ S ∧ IsBlockMatrixFixedPt A₂ B₂ volterraOp satOp D p) := by
  intro S B₁ A₂ B₂ D
  have hS_closed : IsClosed S := isClosed_closedBall
  have hS_pbdd : IsPartiallyBoundedSet S := fun _ hCS _ ↦ isBounded_closedBall.subset hCS
  have h0S : (0 : C(Icc (0 : ℝ) 1, ℝ)) ∈ S := mem_closedBall_self (by norm_num)
  have hB₁_pbdd : IsPartiallyBoundedOn B₁ univ := fun _ _ _ ↦
    (isBounded_image_of_norm_le fun y _ ↦ smul_quarter_add_satOp_norm_le y).subset
      (image_mono (subset_univ _))
  have hT₁'_bdd : IsBounded ((B₁ ∘ (fun z : C(Icc (0 : ℝ) 1, ℝ) ↦ (2 : ℝ) • z) ∘
      volterraOp) '' univ) :=
    isBounded_image_of_norm_le fun _ _ ↦ smul_quarter_add_satOp_norm_le _
  have hT₁'_setNorm : setNorm ((B₁ ∘ (fun z : C(Icc (0 : ℝ) 1, ℝ) ↦ (2 : ℝ) • z) ∘
      volterraOp) '' univ) ≤ 5 / 16 :=
    setNorm_le_of_forall (univ_nonempty.image _) fun _ ⟨_, _, hx⟩ ↦
      hx ▸ smul_quarter_add_satOp_norm_le _
  have hcontr41 : ∀ r > 0,
      setNorm ((B₁ ∘ (fun z : C(Icc (0 : ℝ) 1, ℝ) ↦ (2 : ℝ) • z) ∘ volterraOp) '' univ) *
        ((1 / 16 : ℝ) * (2 * ((1 / 16 : ℝ) * r)) / (1 + 2 * ((1 / 16 : ℝ) * r))) +
        (1 / 4 : ℝ) * r / (1 + r) < r := by
    intro r hr
    have h1 : (1 / 16 : ℝ) * (2 * ((1 / 16 : ℝ) * r)) / (1 + 2 * ((1 / 16 : ℝ) * r)) ≤
        (1 / 16 : ℝ) * (2 * ((1 / 16 : ℝ) * r)) := div_le_self (by linarith) (by linarith)
    have h2 : (1 / 4 : ℝ) * r / (1 + r) ≤ (1 / 4 : ℝ) * r :=
      div_le_self (by linarith) (by linarith)
    have hmul : setNorm ((B₁ ∘ (fun z : C(Icc (0 : ℝ) 1, ℝ) ↦ (2 : ℝ) • z) ∘
        volterraOp) '' univ) *
        ((1 / 16 : ℝ) * (2 * ((1 / 16 : ℝ) * r)) / (1 + 2 * ((1 / 16 : ℝ) * r))) ≤
        (5 / 16 : ℝ) * ((1 / 16 : ℝ) * (2 * ((1 / 16 : ℝ) * r))) :=
      mul_le_mul hT₁'_setNorm h1 (div_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  have hx₀41 : ∃ x₀ : C(Icc (0 : ℝ) 1, ℝ),
      x₀ ≤ satOp x₀ + (B₁ ∘ (fun z ↦ (2 : ℝ) • z) ∘ volterraOp) x₀ *
          (B₁ ∘ (fun z ↦ (2 : ℝ) • z) ∘ volterraOp) x₀ ∨
        satOp x₀ + (B₁ ∘ (fun z ↦ (2 : ℝ) • z) ∘ volterraOp) x₀ *
          (B₁ ∘ (fun z ↦ (2 : ℝ) • z) ∘ volterraOp) x₀ ≤ x₀ :=
    ⟨0, Or.inl (add_nonneg (satOp_nonneg 0)
      (mul_nonneg (smul_quarter_add_satOp_pos (mem_univ _))
        (smul_quarter_add_satOp_pos (mem_univ _))))⟩
  have hthm41 : ∃ p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
      IsBlockMatrixFixedPt satOp B₁ B₁ volterraOp D p :=
    exists_fixedPoint_blockMatrix_of_compact (oneSubInv := fun z ↦ (2 : ℝ) • z)
      OrderClosedTopology.isOrderRegular isOrderNormCompatible_continuousMap
      smul_quarter_add_satOp_pos smul_quarter_add_satOp_pos
      satOp_mono smul_quarter_add_satOp_mono smul_quarter_add_satOp_mono volterraOp_mono
      (satOp_pbdd univ) hB₁_pbdd (volterraOp_pbdd univ)
      satOp_lip smul_quarter_add_satOp_lip (volterraOp_lip univ)
      oneSubInv_halfOp_spec (smul_lip zero_le_two univ)
      ((smul_mono zero_le_two).comp volterraOp_mono)
      smul_quarter_add_satOp_pcont (volterraOp_pcomp univ) hT₁'_bdd hx₀41 hcontr41
  have hcor41 : ∃ p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
      IsBlockMatrixFixedPt satOp B₁ B₁ volterraOp D p := by
    have hD_con : ContractingWith (1 / 2 : ℝ≥0) D := halfOp_contracting
    have hD_inv : oneSubInvOfContracting hD_con = fun z ↦ (2 : ℝ) • z :=
      oneSubInvOfContracting_halfOp
    refine exists_fixedPoint_blockMatrix_of_contraction
      OrderClosedTopology.isOrderRegular isOrderNormCompatible_continuousMap
      smul_quarter_add_satOp_pos smul_quarter_add_satOp_pos
      satOp_mono smul_quarter_add_satOp_mono smul_quarter_add_satOp_mono volterraOp_mono
      (satOp_pbdd univ) hB₁_pbdd (volterraOp_pbdd univ)
      satOp_lip smul_quarter_add_satOp_lip (volterraOp_lip univ)
      hD_con ?_ smul_quarter_add_satOp_pcont (volterraOp_pcomp univ) ?_ ?_ ?_
    · rw [hD_inv]; exact (smul_mono zero_le_two).comp volterraOp_mono
    · rw [hD_inv]; exact hT₁'_bdd
    · rw [hD_inv]; exact hx₀41
    · rw [hD_inv]
      have h2 : (1 - ((1 / 2 : ℝ≥0) : ℝ))⁻¹ = 2 := by norm_num
      simpa only [h2] using hcontr41
  have hcor42 : ∃ xStar : C(Icc (0 : ℝ) 1, ℝ),
      xStar = satOp xStar + B₁ xStar * volterraOp xStar := by
    have hV_setNorm : setNorm (volterraOp '' univ) ≤ 1 / 16 := volterraOp_setNorm_le univ_nonempty
    refine exists_fixedPoint_add_mul_of_partiallyCompact
      OrderClosedTopology.isOrderRegular isOrderNormCompatible_continuousMap
      smul_quarter_add_satOp_pos (volterraOp_pos univ)
      satOp_mono smul_quarter_add_satOp_mono volterraOp_mono
      (satOp_pbdd univ) hB₁_pbdd satOp_lip smul_quarter_add_satOp_lip
      (isPartiallyContinuousOn_of_continuousOn volterraOp_continuous.continuousOn)
      (volterraOp_pcomp univ) (volterraOp_bdd univ)
      ⟨0, Or.inl (add_nonneg (satOp_nonneg 0)
        (mul_nonneg (smul_quarter_add_satOp_pos (mem_univ _)) (volterraOp_nonneg 0)))⟩
      fun r hr ↦ ?_
    have h1 : (1 / 16 : ℝ) * r / (1 + r) ≤ (1 / 16 : ℝ) * r :=
      div_le_self (by linarith) (by linarith)
    have h2 : (1 / 4 : ℝ) * r / (1 + r) ≤ (1 / 4 : ℝ) * r :=
      div_le_self (by linarith) (by linarith)
    have hmul : setNorm (volterraOp '' univ) * ((1 / 16 : ℝ) * r / (1 + r)) ≤
        (1 / 16 : ℝ) * ((1 / 16 : ℝ) * r) :=
      mul_le_mul hV_setNorm h1 (div_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  let quotInv : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun z ↦ (1 / 3 : ℝ) • z
  have hA₂_mono : MonotoneOn A₂ S := (smul_mono (by norm_num)).monotoneOn S
  have hB₂_mono : Monotone B₂ := fun _ _ _ ↦ le_rfl
  have hA₂_lip : IsPartiallyDLipschitzOn (fun r ↦ (1 / 4 : ℝ) * r) A₂ S := smul_lip (by norm_num) S
  have hB₂_lip : IsPartiallyDLipschitzOn (fun r ↦ (0 : ℝ) * r) B₂ univ :=
    ⟨isDFunction_const_mul_id le_rfl, fun _ _ _ _ _ ↦ by simp [B₂]⟩
  have hB₂_norm : ‖(1 / 4 : ℝ) • (1 : C(Icc (0 : ℝ) 1, ℝ))‖ ≤ 1 / 4 :=
    (smul_norm_le (by norm_num) norm_one_c01_le).trans (by norm_num)
  have hquot_mono_all : Monotone quotInv := smul_mono (by norm_num)
  have hquot_sol_all : ∀ z : C(Icc (0 : ℝ) 1, ℝ),
      A₂ (quotInv z) + ((1 / 4 : ℝ) • (1 : C(Icc (0 : ℝ) 1, ℝ))) * z = quotInv z := fun z ↦ by
    ext t
    change (1 / 4 : ℝ) * ((1 / 3 : ℝ) * z t) + ((1 / 4 : ℝ) * 1) * z t = (1 / 3 : ℝ) * z t; ring
  have hquot_uniq_all : ∀ z x : C(Icc (0 : ℝ) 1, ℝ),
      A₂ x + ((1 / 4 : ℝ) • (1 : C(Icc (0 : ℝ) 1, ℝ))) * z = x → x = quotInv z :=
    fun z x hsol ↦ by
      ext t
      have ht := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f t) hsol
      change (1 / 4 : ℝ) * x t + ((1 / 4 : ℝ) * 1) * z t = x t at ht
      change x t = (1 / 3 : ℝ) * z t; linarith
  have hinvV_maps : MapsTo ((fun z : C(Icc (0 : ℝ) 1, ℝ) ↦ (2 : ℝ) • z) ∘ volterraOp) S S := by
    intro x _
    rw [mem_closedBall, dist_zero_right]
    exact (smul_norm_le zero_le_two (volterraOp_norm_le x)).trans (by norm_num)
  have hT₂'_bdd : IsBounded ((B₁ ∘ (fun z : C(Icc (0 : ℝ) 1, ℝ) ↦ (2 : ℝ) • z) ∘
      volterraOp) '' S) := hT₁'_bdd.subset (image_mono (subset_univ _))
  have hclosed_op42 : ∀ x ∈ S, ∀ y ∈ S,
      A₂ x + (B₂ ∘ (fun z ↦ (2 : ℝ) • z) ∘ volterraOp) x *
        (B₁ ∘ (fun z ↦ (2 : ℝ) • z) ∘ volterraOp) y ∈ S := by
    intro x hx y _
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    dsimp only [Function.comp_apply, B₂]
    have hAx : ‖A₂ x‖ ≤ 1 / 2 := (smul_norm_le (by norm_num) hx).trans (by norm_num)
    have hmul : ‖((1 / 4 : ℝ) • (1 : C(Icc (0 : ℝ) 1, ℝ))) * B₁ ((2 : ℝ) • volterraOp y)‖ ≤
        (1 / 4 : ℝ) * (5 / 16) :=
      (norm_mul_le _ _).trans
        (mul_le_mul hB₂_norm (smul_quarter_add_satOp_norm_le _) (norm_nonneg _) (by norm_num))
    exact (norm_add_le _ _).trans (by linarith)
  have hquot_maps42 : MapsTo quotInv ((B₁ ∘ (fun z ↦ (2 : ℝ) • z) ∘ volterraOp) '' S) S := by
    rintro _ ⟨y, _, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact (smul_norm_le (by norm_num)
      (smul_quarter_add_satOp_norm_le ((2 : ℝ) • volterraOp y))).trans (by norm_num)
  have hx₀42 : ∃ x₀ ∈ S,
      x₀ ≤ A₂ x₀ + (B₂ ∘ (fun z ↦ (2 : ℝ) • z) ∘ volterraOp) x₀ *
          (B₁ ∘ (fun z ↦ (2 : ℝ) • z) ∘ volterraOp) x₀ ∨
        A₂ x₀ + (B₂ ∘ (fun z ↦ (2 : ℝ) • z) ∘ volterraOp) x₀ *
          (B₁ ∘ (fun z ↦ (2 : ℝ) • z) ∘ volterraOp) x₀ ≤ x₀ := by
    refine ⟨0, h0S, Or.inl (ContinuousMap.le_def.2 fun t ↦ ?_)⟩
    change (0 : ℝ) ≤ (1 / 4 : ℝ) * 0 + ((1 / 4 : ℝ) * 1) * B₁ ((2 : ℝ) • volterraOp 0) t
    have hB1 : 0 ≤ B₁ ((2 : ℝ) • volterraOp 0) t :=
      ContinuousMap.le_def.1 (smul_quarter_add_satOp_pos (mem_univ ((2 : ℝ) • volterraOp 0))) t
    linarith
  have hthm42 : ∃ p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
      p.1 ∈ S ∧ p.2 ∈ S ∧ IsBlockMatrixFixedPt A₂ B₂ B₁ volterraOp D p :=
    exists_fixedPoint_blockMatrix_of_inverse (oneSubInv := fun z ↦ (2 : ℝ) • z)
      (quotInv := quotInv) hS_closed hS_pbdd smul_quarter_add_satOp_pos
      hA₂_mono hB₂_mono smul_quarter_add_satOp_mono (volterraOp_mono.monotoneOn S)
      hA₂_lip hB₂_lip (volterraOp_lip S) oneSubInv_halfOp_spec (smul_mono zero_le_two)
      (smul_lip zero_le_two univ) hinvV_maps smul_quarter_add_satOp_pcont (volterraOp_pcomp S)
      hT₂'_bdd hclosed_op42 hquot_maps42 (hquot_mono_all.monotoneOn _) (fun z _ ↦ hquot_sol_all z)
      (fun z _ x _ ↦ hquot_uniq_all z x) hx₀42 (fun r hr ↦ by linarith)
  have hcor43 : ∃ p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
      p.1 ∈ S ∧ p.2 ∈ S ∧ IsBlockMatrixFixedPt A₂ B₂ B₁ volterraOp D p := by
    have hD_con : ContractingWith (1 / 2 : ℝ≥0) D := halfOp_contracting
    have hD_inv : oneSubInvOfContracting hD_con = fun z ↦ (2 : ℝ) • z :=
      oneSubInvOfContracting_halfOp
    refine exists_fixedPoint_blockMatrix_of_inverse_contraction (quotInv := quotInv)
      hS_closed hS_pbdd smul_quarter_add_satOp_pos
      hA₂_mono hB₂_mono smul_quarter_add_satOp_mono (volterraOp_mono.monotoneOn S)
      hA₂_lip hB₂_lip (volterraOp_lip S) hD_con halfOp_mono ?_
      smul_quarter_add_satOp_pcont (volterraOp_pcomp S) ?_ ?_ ?_
      (hquot_mono_all.monotoneOn _) (fun z _ ↦ hquot_sol_all z)
      (fun z _ x _ ↦ hquot_uniq_all z x) ?_ (fun r hr ↦ by linarith)
    · rw [hD_inv]; exact hinvV_maps
    · rw [hD_inv]; exact hT₂'_bdd
    · rw [hD_inv]; exact hclosed_op42
    · rw [hD_inv]; exact hquot_maps42
    · rw [hD_inv]; exact hx₀42
  have hcor44 : ∃ p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
      p.1 ∈ S ∧ IsBlockMatrixFixedPt A₂ B₂ volterraOp satOp D p := by
    have hD_con : ContractingWith (1 / 2 : ℝ≥0) D := halfOp_contracting
    have hsat_lipS : IsPartiallyDLipschitzOn (fun r ↦ (1 / 4 : ℝ) * r / (1 + r)) satOp S :=
      ⟨satOp_lip.1, fun x _ y _ hcomp ↦ satOp_lip.2 x (mem_univ _) y (mem_univ _) hcomp⟩
    refine exists_fixedPoint_blockMatrix_of_inverse_contraction_prod (quotInv := quotInv)
      hS_closed hS_pbdd (volterraOp_pos univ)
      hA₂_mono hB₂_mono volterraOp_mono (satOp_mono.monotoneOn S)
      hA₂_lip hB₂_lip hsat_lipS hD_con halfOp_mono (volterraOp_pcc univ)
      ?_ ?_ ?_ (hquot_mono_all.monotoneOn _) (fun z _ ↦ hquot_sol_all z)
      (fun z _ x _ ↦ hquot_uniq_all z x) ?_ (fun r hr ↦ by linarith)
    · exact (volterraOp_bdd univ).subset fun _ ⟨x, _, hx⟩ ↦ ⟨_, mem_univ _, hx⟩
    · intro x hx y _
      rw [mem_closedBall, dist_zero_right] at hx ⊢
      dsimp only [Function.comp_apply, B₂]
      have hAx : ‖A₂ x‖ ≤ 1 / 2 := (smul_norm_le (by norm_num) hx).trans (by norm_num)
      have hmul : ‖((1 / 4 : ℝ) • (1 : C(Icc (0 : ℝ) 1, ℝ))) *
          volterraOp (oneSubInvOfContracting hD_con (satOp y))‖ ≤ (1 / 4 : ℝ) * (1 / 16) :=
        (norm_mul_le _ _).trans
          (mul_le_mul hB₂_norm (volterraOp_norm_le _) (norm_nonneg _) (by norm_num))
      exact (norm_add_le _ _).trans (by linarith)
    · rintro _ ⟨y, _, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      exact (smul_norm_le (by norm_num)
        (volterraOp_norm_le (oneSubInvOfContracting hD_con (satOp y)))).trans (by norm_num)
    · refine ⟨0, h0S, Or.inl (ContinuousMap.le_def.2 fun t ↦ ?_)⟩
      change (0 : ℝ) ≤ (1 / 4 : ℝ) * 0 + ((1 / 4 : ℝ) * 1) *
        volterraOp (oneSubInvOfContracting hD_con (satOp 0)) t
      have hv0 : 0 ≤ volterraOp (oneSubInvOfContracting hD_con (satOp 0)) t :=
        ContinuousMap.le_def.1 (volterraOp_nonneg _) t
      linarith
  exact ⟨⟨volterraOp_pcomp univ, hthm41⟩, ⟨halfOp_contracting, hcor41⟩, hcor42,
    ⟨oneSubInv_halfOp_spec, hthm42⟩, ⟨halfOp_contracting, hcor43⟩,
    ⟨volterraOp_pcc univ, hcor44⟩⟩

end SectionTwoToFourWitnesses

end Papers.arxiv_2301_03336
