module

public import Papers.arxiv_2305_06682.EnergyDissipation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Non-Integrability Counterexample Without Coercivity for Dual Subgradient Flow

This module constructs an explicit regularizer `J : ℝ² → EReal` and projection
`A : ℝ² →L[ℝ] ℝ¹` (`A (x₀, x₁) = x₀`) showing that without coercivity of `J`, a coupled
primal–dual trajectory `(x, y)` with locally Bochner-integrable `x` may fail to exist even when
`J` is proper, convex, and lower semicontinuous, `(0, 0)` is a primal–dual solution for `f = 0`,
`f^δ = -1` satisfies `NoiseBound 0 f^δ 1`, `HasDualChainRule J A` holds, and `∂D_δ(-1)` is
nonempty.

## Main declarations

- `Papers.arxiv_2305_06682.counterexampleDualCore`,
  `Papers.arxiv_2305_06682.counterexampleDual`, `Papers.arxiv_2305_06682.counterexampleJ`,
  `Papers.arxiv_2305_06682.counterexampleA`, `Papers.arxiv_2305_06682.counterexampleF`,
  `Papers.arxiv_2305_06682.counterexampleFDelta`, `Papers.arxiv_2305_06682.counterexampleY0`.
- `Papers.arxiv_2305_06682.counterexampleJ_nonneg_and_le`: global bound `0 ≤ J(x) ≤ ‖x‖^2 / 4`.
- `Papers.arxiv_2305_06682.counterexample_no_integrable_primal_trajectory`: verification of all
  standing assumptions and non-existence of a locally integrable primal trajectory for `y(0) = -1`.

## Source correspondence

Read against `RegDF.tex` (`arXiv:2305.06682`, Sections 3–4,
Theorem 3.1 `\label{basiccor}` & Proposition 4.1 `\label{propexistence}`): Case-1 source erratum
showing that local Bochner integrability of `x` requires coercivity / domain hypotheses beyond
Standing Assumptions `\label{genass}`,
and `\label{assumptionchainrule}`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2305_06682

section Definitions

/-- Nonnegative piecewise-rational core of the counterexample dual functional on `ℝ²`. -/
def counterexampleDualCore (u : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (⨆ s : {r : ℝ // 0 < r}, ((s.1 * u 0 + s.1⁻¹ * u 1 - s.1 ^ 2 / 4 : ℝ) : EReal)) ⊔ (0 : EReal)

theorem counterexampleDualCore_def (u : EuclideanSpace ℝ (Fin 2)) : counterexampleDualCore u =
    (⨆ s : {r : ℝ // 0 < r}, ((s.1 * u 0 + s.1⁻¹ * u 1 - s.1 ^ 2 / 4 : ℝ) : EReal)) ⊔
      (0 : EReal) := (rfl)

/-- Dual functional `J⋆ : ℝ² → EReal` obtained by adding `u₀^2 + u₁^2`. -/
def counterexampleDual (u : EuclideanSpace ℝ (Fin 2)) : EReal :=
  counterexampleDualCore u + ((u 0 ^ 2 + u 1 ^ 2 : ℝ) : EReal)

theorem counterexampleDual_def (u : EuclideanSpace ℝ (Fin 2)) : counterexampleDual u =
    counterexampleDualCore u + ((u 0 ^ 2 + u 1 ^ 2 : ℝ) : EReal) := (rfl)

/-- Regularizer `J : ℝ² → EReal` defined as the Fenchel conjugate of `counterexampleDual`. -/
def counterexampleJ (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) counterexampleDual x

theorem counterexampleJ_def (x : EuclideanSpace ℝ (Fin 2)) : counterexampleJ x =
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) counterexampleDual x := (rfl)

/-- Forward operator `A : ℝ² →L[ℝ] ℝ¹` projecting `(x₀, x₁)` onto `x₀`. -/
def counterexampleA : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem counterexampleA_def (x : EuclideanSpace ℝ (Fin 2)) :
    counterexampleA x = WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0) := (rfl)
@[simp] theorem counterexampleA_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    counterexampleA x i = x 0 := (rfl)

/-- Exact noiseless datum `f = 0 ∈ ℝ¹`. -/
def counterexampleF : EuclideanSpace ℝ (Fin 1) := 0
theorem counterexampleF_def : counterexampleF = 0 := (rfl)
@[simp] theorem counterexampleF_apply (i : Fin 1) : counterexampleF i = 0 := (rfl)

/-- Noisy observation `f^δ = -1 ∈ ℝ¹` at noise level `δ = 1`. -/
def counterexampleFDelta : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ -1)
theorem counterexampleFDelta_def : counterexampleFDelta = WithLp.toLp 2 (fun _ : Fin 1 ↦ -1) :=
  (rfl)
@[simp] theorem counterexampleFDelta_apply (i : Fin 1) : counterexampleFDelta i = -1 := (rfl)

/-- Initial dual datum `y₀ = -1 ∈ ℝ¹`. -/
def counterexampleY0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ -1)
theorem counterexampleY0_def : counterexampleY0 = WithLp.toLp 2 (fun _ : Fin 1 ↦ -1) := (rfl)
@[simp] theorem counterexampleY0_apply (i : Fin 1) : counterexampleY0 i = -1 := (rfl)

end Definitions

section Helpers

private def dualBranch (s : {r : ℝ // 0 < r}) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  s.1 * u 0 + s.1⁻¹ * u 1 - s.1 ^ 2 / 4 + u 0 ^ 2 + u 1 ^ 2

private def dualQuad (u : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 ^ 2 + u 1 ^ 2

private lemma dualQuad_le_counterexampleDual (u : EuclideanSpace ℝ (Fin 2)) :
    ((dualQuad u : ℝ) : EReal) ≤ counterexampleDual u := by
  rw [counterexampleDual_def, counterexampleDualCore_def, dualQuad]
  have h := add_le_add_left (le_sup_right : (0 : EReal) ≤ (⨆ s : {r : ℝ // 0 < r},
    ((s.1 * u 0 + s.1⁻¹ * u 1 - s.1 ^ 2 / 4 : ℝ) : EReal)) ⊔ (0 : EReal))
    ((u 0 ^ 2 + u 1 ^ 2 : ℝ) : EReal)
  rwa [zero_add] at h

private lemma dualBranch_le_counterexampleDual (s : {r : ℝ // 0 < r})
    (u : EuclideanSpace ℝ (Fin 2)) : ((dualBranch s u : ℝ) : EReal) ≤ counterexampleDual u := by
  rw [counterexampleDual_def, counterexampleDualCore_def, dualBranch]
  have hsup : ((s.1 * u 0 + s.1⁻¹ * u 1 - s.1 ^ 2 / 4 : ℝ) : EReal) ≤
      (⨆ t : {r : ℝ // 0 < r}, ((t.1 * u 0 + t.1⁻¹ * u 1 - t.1 ^ 2 / 4 : ℝ) : EReal)) ⊔
        (0 : EReal) :=
    le_sup_of_le_left (le_iSup (fun t : {r : ℝ // 0 < r} ↦
      ((t.1 * u 0 + t.1⁻¹ * u 1 - t.1 ^ 2 / 4 : ℝ) : EReal)) s)
  have hadd := add_le_add_left hsup ((u 0 ^ 2 + u 1 ^ 2 : ℝ) : EReal)
  rw [← EReal.coe_add] at hadd
  rwa [show s.1 * u 0 + s.1⁻¹ * u 1 - s.1 ^ 2 / 4 + u 0 ^ 2 + u 1 ^ 2 =
    (s.1 * u 0 + s.1⁻¹ * u 1 - s.1 ^ 2 / 4) + (u 0 ^ 2 + u 1 ^ 2) by ring]

private lemma counterexampleDual_ne_bot (u : EuclideanSpace ℝ (Fin 2)) : counterexampleDual u ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (dualQuad_le_counterexampleDual u)

private lemma counterexampleDual_le_coe_iff (u : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    counterexampleDual u ≤ (r : EReal) ↔
      (∀ s : {r : ℝ // 0 < r}, dualBranch s u ≤ r) ∧ dualQuad u ≤ r := by
  constructor
  · exact fun h ↦ ⟨fun s ↦ EReal.coe_le_coe_iff.mp ((dualBranch_le_counterexampleDual s u).trans h),
      EReal.coe_le_coe_iff.mp ((dualQuad_le_counterexampleDual u).trans h)⟩
  · rintro ⟨hs, hq⟩; rw [counterexampleDual_def, counterexampleDualCore_def]
    have hcore : (⨆ s : {r : ℝ // 0 < r}, ((s.1 * u 0 + s.1⁻¹ * u 1 - s.1 ^ 2 / 4 : ℝ) : EReal)) ⊔
        (0 : EReal) ≤ ((r - (u 0 ^ 2 + u 1 ^ 2) : ℝ) : EReal) :=
      sup_le (iSup_le fun s ↦ EReal.coe_le_coe_iff.mpr
          (by have := hs s; dsimp [dualBranch] at this; linarith))
        (EReal.coe_le_coe_iff.mpr (by dsimp [dualQuad] at hq; linarith))
    have hadd := add_le_add_left hcore ((u 0 ^ 2 + u 1 ^ 2 : ℝ) : EReal)
    rwa [← EReal.coe_add, sub_add_cancel] at hadd

private lemma convex_quad_epigraph (c₁ c₂ c₀ : ℝ) : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ |
    c₁ * p.1 0 + c₂ * p.1 1 + c₀ + p.1 0 ^ 2 + p.1 1 ^ 2 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at hp hq ⊢
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  have hp' := mul_le_mul_of_nonneg_left hp ha; have hq' := mul_le_mul_of_nonneg_left hq hb
  have hdiff : a * (c₁ * p.1 0 + c₂ * p.1 1 + c₀ + p.1 0 ^ 2 + p.1 1 ^ 2) +
      (1 - a) * (c₁ * q.1 0 + c₂ * q.1 1 + c₀ + q.1 0 ^ 2 + q.1 1 ^ 2) -
      (c₁ * (a * p.1 0 + (1 - a) * q.1 0) + c₂ * (a * p.1 1 + (1 - a) * q.1 1) + c₀ +
        (a * p.1 0 + (1 - a) * q.1 0) ^ 2 + (a * p.1 1 + (1 - a) * q.1 1) ^ 2) =
      a * (1 - a) * ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2) := by ring
  linarith [show 0 ≤ a * (1 - a) * ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2) by positivity]

private lemma convex_epigraph_counterexampleDual :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | counterexampleDual p.1 ≤ (p.2 : EReal)} := by
  have hset : {p : EuclideanSpace ℝ (Fin 2) × ℝ | counterexampleDual p.1 ≤ (p.2 : EReal)} =
      (⋂ s : {r : ℝ // 0 < r}, {p : EuclideanSpace ℝ (Fin 2) × ℝ |
        s.1 * p.1 0 + s.1⁻¹ * p.1 1 + (-s.1 ^ 2 / 4) + p.1 0 ^ 2 + p.1 1 ^ 2 ≤ p.2}) ∩
        {p : EuclideanSpace ℝ (Fin 2) × ℝ |
          0 * p.1 0 + 0 * p.1 1 + 0 + p.1 0 ^ 2 + p.1 1 ^ 2 ≤ p.2} := by
    ext p; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, counterexampleDual_le_coe_iff,
      dualBranch, dualQuad, zero_mul, add_zero]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun s ↦ ?_, ?_⟩ <;>
      [have := h1 s; skip; have := h1 s; skip] <;> linarith
  rw [hset]; exact (convex_iInter fun s : {r : ℝ // 0 < r} ↦
    convex_quad_epigraph s.1 s.1⁻¹ (-s.1 ^ 2 / 4)).inter (convex_quad_epigraph 0 0 0)

private lemma lowerSemicontinuous_counterexampleDual : LowerSemicontinuous counterexampleDual := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  induction y using EReal.rec with
  | bot =>
    rw [show counterexampleDual ⁻¹' Iic ⊥ = ∅ by
      ext u; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      exact counterexampleDual_ne_bot u]
    exact isClosed_empty
  | coe r =>
    rw [show counterexampleDual ⁻¹' Iic (r : EReal) =
        (⋂ s : {t : ℝ // 0 < t}, {u : EuclideanSpace ℝ (Fin 2) | dualBranch s u ≤ r}) ∩
          {u : EuclideanSpace ℝ (Fin 2) | dualQuad u ≤ r} by
      ext u; simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_iInter, mem_ofPred_eq,
        counterexampleDual_le_coe_iff]]
    refine IsClosed.inter (isClosed_iInter fun s ↦ isClosed_Iic.preimage
      (by unfold dualBranch; fun_prop : Continuous fun u ↦ dualBranch s u))
      (isClosed_Iic.preimage (by unfold dualQuad; fun_prop : Continuous dualQuad))
  | top => rw [show counterexampleDual ⁻¹' Iic ⊤ = univ by ext u; simp]; exact isClosed_univ

private lemma counterexampleDual_axis (u₀ : ℝ) :
    counterexampleDual (WithLp.toLp 2 ![u₀, 0]) =
      ((if 0 < u₀ then 2 * u₀ ^ 2 else u₀ ^ 2 : ℝ) : EReal) := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u₀, 0]
  split_ifs with hpos
  · refine le_antisymm ?_ ?_
    · rw [counterexampleDual_le_coe_iff]
      exact ⟨fun s ↦ by dsimp [dualBranch, u]; nlinarith [sq_nonneg (s.1 - 2 * u₀)],
        by dsimp [dualQuad, u]; nlinarith [sq_nonneg u₀]⟩
    · have hs₀ : 0 < 2 * u₀ := by linarith
      have hbr := dualBranch_le_counterexampleDual ⟨2 * u₀, hs₀⟩ u
      rwa [show dualBranch ⟨2 * u₀, hs₀⟩ u = 2 * u₀ ^ 2 by dsimp [dualBranch, u]; ring] at hbr
  · refine le_antisymm ?_ ?_
    · rw [counterexampleDual_le_coe_iff]; have hu₀_le : u₀ ≤ 0 := not_lt.mp hpos
      exact ⟨fun s ↦ by dsimp [dualBranch, u]; nlinarith
        [mul_nonpos_of_nonneg_of_nonpos s.2.le hu₀_le, sq_nonneg s.1],
        by dsimp [dualQuad, u]; ring_nf; exact le_rfl⟩
    · have hq := dualQuad_le_counterexampleDual u
      rwa [show dualQuad u = u₀ ^ 2 by dsimp [dualQuad, u]; ring] at hq

private lemma counterexampleDual_zero : counterexampleDual 0 = 0 := by
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 0] := by
    ext i; fin_cases i <;> rfl
  rw [hzero, counterexampleDual_axis 0]; simp

private lemma counterexampleJ_eq : counterexampleJ =
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) counterexampleDual :=
  funext counterexampleJ_def

private lemma biconjugate_counterexampleDual :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) counterexampleJ =
      counterexampleDual := by
  rw [counterexampleJ_eq]; exact TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    convex_epigraph_counterexampleDual lowerSemicontinuous_counterexampleDual
    counterexampleDual_ne_bot

end Helpers

section MainResults

/-- Global quadratic growth bound `0 ≤ J(x) ≤ ‖x‖^2 / 4` on `ℝ²` for `counterexampleJ`. -/
theorem counterexampleJ_nonneg_and_le (x : EuclideanSpace ℝ (Fin 2)) :
    (0 : EReal) ≤ counterexampleJ x ∧ counterexampleJ x ≤ ((‖x‖ ^ 2 / 4 : ℝ) : EReal) := by
  rw [counterexampleJ_def]; constructor
  · simpa [counterexampleDual_zero] using
      TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) counterexampleDual 0 x
  · refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (Fin 2))) fun u ↦ ?_
    have hnorm_u : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_two]; ring
    have hinner : innerₗ (EuclideanSpace ℝ (Fin 2)) u x - (u 0 ^ 2 + u 1 ^ 2) ≤ ‖x‖ ^ 2 / 4 := by
      rw [innerₗ_apply_apply, ← hnorm_u]
      nlinarith [real_inner_le_norm u x, sq_nonneg (‖u‖ - ‖x‖ / 2)]
    exact (EReal.sub_le_sub le_rfl (dualQuad_le_counterexampleDual u)).trans
      (by rw [← EReal.coe_sub]; exact EReal.coe_le_coe_iff.mpr hinner)

private lemma counterexampleJ_isProperConvexLsc : IsProperConvexLsc counterexampleJ := by
  refine ⟨(TauCeti.isProper_def counterexampleJ).2 ⟨fun x ↦ TauCeti.fenchelConjugate_ne_bot
    (innerₗ _) (by rw [counterexampleDual_zero]; exact EReal.zero_ne_top) x, ⟨0, by
      have hle := (counterexampleJ_nonneg_and_le 0).2
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, EReal.coe_zero] at hle
      exact ne_top_of_le_ne_top EReal.zero_ne_top hle⟩⟩, ?_, ?_⟩ <;> rw [counterexampleJ_eq]
  · exact TauCeti.convex_epigraph_fenchelConjugate (innerₗ _) counterexampleDual
  · exact TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ counterexampleDual

private lemma neg_adjoint_counterexampleA (y : EuclideanSpace ℝ (Fin 1)) :
    -(ContinuousLinearMap.adjoint counterexampleA y) = WithLp.toLp 2 ![-y 0, 0] := by
  have hadj : ∀ i : Fin 2, ContinuousLinearMap.adjoint counterexampleA y i = ![y 0, 0] i := by
    intro i; have hinner := ContinuousLinearMap.adjoint_inner_left counterexampleA
      (WithLp.toLp 2 (Pi.single i (1 : ℝ))) y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_one, Fin.sum_univ_two, Pi.single_apply, counterexampleA_apply] at hinner
    fin_cases i <;> simp at hinner ⊢ <;> linarith
  ext i; fin_cases i <;> simp [hadj]

private lemma counterexampleDual_neg_adjoint (y : EuclideanSpace ℝ (Fin 1)) :
    counterexampleDual (-(ContinuousLinearMap.adjoint counterexampleA y)) =
      ((if y 0 < 0 then 2 * y 0 ^ 2 else y 0 ^ 2 : ℝ) : EReal) := by
  rw [neg_adjoint_counterexampleA, counterexampleDual_axis (-y 0)]; congr 1
  by_cases hy : y 0 < 0
  · simp [hy, neg_pos.mpr hy]
  · simp [hy, show ¬(0 < -y 0) from fun h ↦ hy (neg_pos.mp h)]

private lemma inexactDual_counterexample_eq (y : EuclideanSpace ℝ (Fin 1)) :
    inexactDual counterexampleJ counterexampleA counterexampleFDelta y =
      (((if y 0 < 0 then 2 * y 0 ^ 2 else y 0 ^ 2) - y 0 : ℝ) : EReal) := by
  rw [inexactDual_def, biconjugate_counterexampleDual, counterexampleDual_neg_adjoint]
  have hinner : ⟪counterexampleFDelta, y⟫_ℝ = -y 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [hinner, ← EReal.coe_add]; ring_nf

private lemma counterexample_isPrimalDualSol :
    IsPrimalDualSol counterexampleJ counterexampleA counterexampleF 0 0 :=
  { subgrad := by
      have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) counterexampleDual 0 := by
        rw [TauCeti.mem_subdifferential_iff]
        refine ⟨counterexampleDual_ne_bot 0,
          by rw [counterexampleDual_zero]; exact EReal.zero_ne_top, fun u ↦ ?_⟩
        simp only [counterexampleDual_zero, innerₗ_apply_apply, inner_zero_right,
          EReal.coe_zero, add_zero]
        exact (EReal.coe_le_coe_iff.mpr (by dsimp [dualQuad]; positivity)).trans
          (dualQuad_le_counterexampleDual u)
      have hconj := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin 2))) h0
      rw [flip_innerₗ, ← counterexampleJ_eq] at hconj; simpa using hconj
    feasible := by ext i; fin_cases i; simp }

private lemma counterexample_noiseBound : NoiseBound counterexampleF counterexampleFDelta 1 :=
  { nonneg := zero_le_one
    bound := by
      rw [counterexampleF_def, sub_zero]
      have hsq : ‖counterexampleFDelta‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, dotProduct, Fin.sum_univ_one]; simp
      nlinarith [norm_nonneg counterexampleFDelta] }

private lemma subdifferential_counterexampleDual_neg_adjoint (y : EuclideanSpace ℝ (Fin 1)) :
    (if y 0 < 0 then WithLp.toLp 2 ![-4 * y 0, (-2 * y 0)⁻¹]
      else WithLp.toLp 2 ![-2 * y 0, 0]) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) counterexampleDual
        (-(ContinuousLinearMap.adjoint counterexampleA y)) := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨counterexampleDual_ne_bot _,
    by rw [counterexampleDual_neg_adjoint]; exact EReal.coe_ne_top _, fun u ↦ ?_⟩
  rw [counterexampleDual_neg_adjoint]
  by_cases hy0 : y 0 < 0
  · simp only [hy0, ↓reduceIte]; have hs₀ : 0 < -2 * y 0 := by linarith
    have hinner : ((2 * y 0 ^ 2 : ℝ) : EReal) + ((innerₗ (EuclideanSpace ℝ (Fin 2))
          (u - -(ContinuousLinearMap.adjoint counterexampleA y))
          (WithLp.toLp 2 ![-4 * y 0, (-2 * y 0)⁻¹]) : ℝ) : EReal) =
        ((dualBranch ⟨-2 * y 0, hs₀⟩ u - ((u 0 + y 0) ^ 2 + u 1 ^ 2) : ℝ) : EReal) := by
      simp only [innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_two, PiLp.sub_apply, neg_adjoint_counterexampleA,
        Matrix.cons_val_zero, Matrix.cons_val_one, dualBranch, ← EReal.coe_add]; congr 1; ring
    rw [hinner]; exact (EReal.coe_le_coe_iff.mpr
      (by nlinarith [sq_nonneg (u 0 + y 0), sq_nonneg (u 1)])).trans
      (dualBranch_le_counterexampleDual ⟨-2 * y 0, hs₀⟩ u)
  · simp only [hy0, ↓reduceIte]
    have hinner : ((y 0 ^ 2 : ℝ) : EReal) + ((innerₗ (EuclideanSpace ℝ (Fin 2))
          (u - -(ContinuousLinearMap.adjoint counterexampleA y))
          (WithLp.toLp 2 ![-2 * y 0, 0]) : ℝ) : EReal) =
        ((dualQuad u - ((u 0 + y 0) ^ 2 + u 1 ^ 2) : ℝ) : EReal) := by
      simp only [innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_two, PiLp.sub_apply, neg_adjoint_counterexampleA,
        Matrix.cons_val_zero, Matrix.cons_val_one, dualQuad, ← EReal.coe_add]; congr 1; ring
    rw [hinner]; exact (EReal.coe_le_coe_iff.mpr
      (by nlinarith [sq_nonneg (u 0 + y 0), sq_nonneg (u 1)])).trans
      (dualQuad_le_counterexampleDual u)

private lemma counterexample_hasDualChainRule :
    HasDualChainRule counterexampleJ counterexampleA := by
  intro y; rw [biconjugate_counterexampleDual]
  have hcomp_eq : (fun z : EuclideanSpace ℝ (Fin 1) ↦
      counterexampleDual (-(ContinuousLinearMap.adjoint counterexampleA z))) =
      fun z : EuclideanSpace ℝ (Fin 1) ↦
        ((if z 0 < 0 then 2 * z 0 ^ 2 else z 0 ^ 2 : ℝ) : EReal) := by
    ext z; exact counterexampleDual_neg_adjoint z
  rw [hcomp_eq]; ext v; simp only [mem_image]; constructor
  · intro hv; rw [TauCeti.mem_subdifferential_iff] at hv; obtain ⟨_, _, hall⟩ := hv
    set d : ℝ := if y 0 < 0 then 4 * y 0 else 2 * y 0
    have hquad : ∀ h : ℝ, (v 0 - d) * h ≤ 2 * h ^ 2 := by
      intro h; have hstep := hall (y + WithLp.toLp 2 (fun _ : Fin 1 ↦ h))
      simp only [innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_one, PiLp.add_apply, add_sub_cancel_left,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
      rw [sub_mul]; dsimp [d] at hstep ⊢
      by_cases hy0 : y 0 < 0 <;> by_cases hyh : y 0 + h < 0 <;>
        simp only [hy0, hyh, ↓reduceIte] at hstep ⊢ <;> ring_nf at hstep ⊢
      · linarith
      · nlinarith [sq_nonneg (y 0 + h)]
      · have hneg : 0 ≤ y 0 * (-y 0 - 2 * h) := mul_nonneg (not_lt.mp hy0) (by linarith)
        ring_nf at hneg; linarith
      · nlinarith [sq_nonneg h]
    have hsq : (v 0 - d) ^ 2 ≤ 0 := by nlinarith [hquad ((v 0 - d) / 4)]
    have hv0 : v 0 = d := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    refine ⟨_, subdifferential_counterexampleDual_neg_adjoint y, ?_⟩
    ext i; fin_cases i; by_cases hy0 : y 0 < 0 <;> simp [hv0, d, hy0]
  · rintro ⟨x, hx, rfl⟩
    have hadj : ∀ (w : EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 2)),
        innerₗ (EuclideanSpace ℝ (Fin 1)) w (-counterexampleA z) =
          innerₗ (EuclideanSpace ℝ (Fin 2)) (-(ContinuousLinearMap.adjoint counterexampleA w)) z :=
      fun w z ↦ by simp [innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right,
        real_inner_comm]
    have hcomp := TauCeti.image_subdifferential_comp_subset
      (innerₗ (EuclideanSpace ℝ (Fin 1))) (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (-ContinuousLinearMap.adjoint counterexampleA).toLinearMap
      (-counterexampleA).toLinearMap hadj counterexampleDual y
    change _ ⊆ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun z ↦ counterexampleDual (-(ContinuousLinearMap.adjoint counterexampleA z))) y at hcomp
    rw [hcomp_eq] at hcomp; exact hcomp ⟨x, hx, rfl⟩

private lemma counterexample_inexactDual_subgrad_nonempty :
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (inexactDual counterexampleJ counterexampleA counterexampleFDelta)
      counterexampleY0).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ -5), ?_⟩
  rw [TauCeti.mem_subdifferential_iff]
  simp only [inexactDual_counterexample_eq, counterexampleY0_apply,
    show (-1 : ℝ) < 0 by norm_num, ↓reduceIte, ne_eq, EReal.coe_ne_bot,
    not_false_eq_true, EReal.coe_ne_top, true_and]
  intro z; simp only [innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_one, PiLp.sub_apply, counterexampleY0_apply,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  split_ifs with hz
  · nlinarith [sq_nonneg (z 0 + 1)]
  · nlinarith [sq_nonneg (z 0), not_lt.mp hz]

private def exactUnit : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private def exactDualCurve (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  ((1 - 5 * Real.exp (-4 * t)) / 4) • exactUnit

private lemma exactUnit_norm : ‖exactUnit‖ = 1 := by
  have hsq : ‖exactUnit‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_one]; simp [exactUnit]
  nlinarith [norm_nonneg exactUnit]

private lemma exactDualCurve_zero : exactDualCurve 0 = counterexampleY0 := by
  ext i; fin_cases i; simp [exactDualCurve, exactUnit]; norm_num

private lemma exactDualScalar_hasDerivAt (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 - 5 * Real.exp (-4 * u)) / 4) (5 * Real.exp (-4 * t)) t := by
  convert ((hasDerivAt_const t (1 : ℝ)).sub
    (((hasDerivAt_id' t).const_mul (-4 : ℝ)).exp.const_mul 5)).div_const 4 using 1; ring

private lemma exactDualCurve_hasDerivAt (t : ℝ) :
    HasDerivAt exactDualCurve ((5 * Real.exp (-4 * t)) • exactUnit) t :=
  (exactDualScalar_hasDerivAt t).smul_const exactUnit

private lemma exactDualCurve_lipschitzOn : LipschitzOnWith 5 exactDualCurve (Ici (0 : ℝ)) := by
  let φ : ℝ → ℝ := fun u ↦ (1 - 5 * Real.exp (-4 * u)) / 4
  have hbound : ∀ u ∈ Ici (0 : ℝ), ‖deriv φ u‖ ≤ 5 := fun u hu ↦ by
    rw [(exactDualScalar_hasDerivAt u).deriv, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp hu] : -4 * u ≤ 0)]
  rw [lipschitzOnWith_iff_dist_le_mul]; intro t₁ ht₁ t₂ ht₂
  have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ (exactDualScalar_hasDerivAt u).differentiableAt) hbound ht₂ ht₁
  rw [Real.norm_eq_abs, ← Real.dist_eq] at hmvt
  rwa [show dist (exactDualCurve t₁) (exactDualCurve t₂) = |φ t₁ - φ t₂| by
    rw [dist_eq_norm]; dsimp [exactDualCurve, φ]
    rw [← sub_smul, norm_smul, exactUnit_norm, mul_one, Real.norm_eq_abs]]

private lemma exactDualCurve_subgrad {t : ℝ} (ht : t ∈ Icc 0 ((1 / 4 : ℝ) * Real.log 5)) :
    -((5 * Real.exp (-4 * t)) • exactUnit) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (inexactDual counterexampleJ counterexampleA counterexampleFDelta)
        (exactDualCurve t) := by
  rw [TauCeti.mem_subdifferential_iff]
  simp only [inexactDual_counterexample_eq, ne_eq, EReal.coe_ne_bot, not_false_eq_true,
    EReal.coe_ne_top, true_and]
  have hexp_le : Real.exp (4 * t) ≤ 5 :=
    (Real.exp_le_exp.mpr (by linarith [ht.2])).trans_eq (Real.exp_log (by norm_num))
  have hexp_inv : 1 ≤ 5 * Real.exp (-4 * t) := by
    rw [show (-4 * t : ℝ) = -(4 * t) by ring, Real.exp_neg]
    exact (le_mul_inv_iff₀ (Real.exp_pos (4 * t))).mpr (by linarith)
  have hr_nonpos : exactDualCurve t 0 ≤ 0 := by dsimp [exactDualCurve, exactUnit]; linarith
  have hr_branch : (if exactDualCurve t 0 < 0 then 2 * exactDualCurve t 0 ^ 2 else
      exactDualCurve t 0 ^ 2) = 2 * exactDualCurve t 0 ^ 2 := by split_ifs <;> nlinarith
  have hvel : (-((5 * Real.exp (-4 * t)) • exactUnit)) 0 = 4 * exactDualCurve t 0 - 1 := by
    dsimp [exactDualCurve, exactUnit]; simp; ring
  intro z; simp only [hr_branch, innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_one, PiLp.sub_apply, ← EReal.coe_add,
    EReal.coe_le_coe_iff, hvel]
  split_ifs with hz
  · nlinarith [sq_nonneg (z 0 - exactDualCurve t 0)]
  · nlinarith [sq_nonneg (z 0), sq_nonneg (exactDualCurve t 0),
      mul_nonpos_of_nonpos_of_nonneg hr_nonpos (not_lt.mp hz)]

private lemma dualSubgradientFlow_eq_exactDualCurve
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hy0 : y 0 = counterexampleY0)
    (hsol : IsDualSubgradientFlowSol counterexampleJ counterexampleA counterexampleFDelta x y)
    {t : ℝ} (ht : t ∈ Icc 0 ((1 / 4 : ℝ) * Real.log 5)) : y t = exactDualCurve t := by
  let g : ℝ → ℝ := fun s ↦ (1 / 2) * ‖y s - exactDualCurve s‖ ^ 2
  let vel : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦
    (counterexampleA (x s) - counterexampleFDelta) - (5 * Real.exp (-4 * s)) • exactUnit
  have hg_ac : AbsolutelyContinuousOnInterval g 0 t := by
    obtain ⟨L, hL⟩ := hsol.lipschitz_y
    have hsub : uIcc 0 t ⊆ Ici (0 : ℝ) := by rw [uIcc_of_le ht.1]; exact Icc_subset_Ici_self
    have hdiff_lip : LipschitzOnWith (L + 5) (fun s ↦ y s - exactDualCurve s) (uIcc 0 t) :=
      (hL.mono hsub).sub (exactDualCurve_lipschitzOn.mono hsub)
    obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hdiff_lip.continuousOn
    exact (lipschitzOnWith_half_norm_sq hdiff_lip hB).absolutelyContinuousOnInterval
  have hder : ∀ᵐ s ∂volume.restrict (uIoc 0 t),
      HasDerivAt g ⟪y s - exactDualCurve s, vel s⟫_ℝ s := by
    have hae1 : ∀ᵐ s ∂volume.restrict (uIoc 0 t),
        HasDerivAt y (counterexampleA (x s) - counterexampleFDelta) s := by
      rw [uIoc_of_le ht.1]
      exact ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hsol.ae_hasDerivAt_y
    filter_upwards [hae1] with s hs1
    have hd := (hs1.sub (exactDualCurve_hasDerivAt s)).norm_sq.const_mul (1 / 2)
    dsimp only [Pi.sub_apply] at hd
    rwa [show (1 / 2 : ℝ) * (2 * ⟪y s - exactDualCurve s, vel s⟫_ℝ) =
      ⟪y s - exactDualCurve s, vel s⟫_ℝ by ring] at hd
  have hint : ∫ s in (0 : ℝ)..t, ⟪y s - exactDualCurve s, vel s⟫_ℝ = g t - g 0 := by
    refine Eq.trans (intervalIntegral.integral_congr_ae ?_) hg_ac.integral_deriv_eq_sub
    rw [ae_restrict_iff' measurableSet_uIoc] at hder
    filter_upwards [hder] with s hs hmem; exact (hs hmem).deriv.symm
  have hnonpos : ∫ s in (0 : ℝ)..t, ⟪y s - exactDualCurve s, vel s⟫_ℝ ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_nonpos measurableSet_Ioc fun s hs ↦ ?_
    have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (hsol.neg_vel_mem_subdifferential_inexactDual hs.1.le)
      (exactDualCurve_subgrad ⟨hs.1.le, hs.2.trans ht.2⟩)
    dsimp [vel]; simp only [innerₗ_apply_apply, inner_neg_right, inner_sub_left,
      inner_sub_right, real_inner_comm] at hmono ⊢; linarith
  have hg0 : g 0 = 0 := by simp [g, hy0, exactDualCurve_zero]
  have hgt : g t ≤ 0 := by linarith
  have hnorm0 : ‖y t - exactDualCurve t‖ ≤ 0 := by
    dsimp [g] at hgt; nlinarith [norm_nonneg (y t - exactDualCurve t)]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hnorm0)

private lemma counterexampleDual_pert_le {u₀ : ℝ} (hu₀ : 0 < u₀) :
    counterexampleDual (WithLp.toLp 2 ![u₀, -(u₀ ^ 3 / 2)]) ≤
      ((11 / 6 * u₀ ^ 2 + (u₀ ^ 3 / 2) ^ 2 : ℝ) : EReal) := by
  rw [counterexampleDual_le_coe_iff]; have hε : 0 < u₀ ^ 3 / 2 := by positivity
  refine ⟨fun s ↦ ?_, by dsimp [dualQuad]; nlinarith [sq_nonneg u₀]⟩
  dsimp [dualBranch]
  by_cases hs : s.1 ≤ 3 * u₀
  · have h := mul_le_mul_of_nonneg_right (inv_anti₀ s.2 hs) hε.le
    rw [show (3 * u₀)⁻¹ * (u₀ ^ 3 / 2) = u₀ ^ 2 / 6 by field_simp; ring] at h
    have hterm : s.1⁻¹ * -(u₀ ^ 3 / 2) ≤ -(u₀ ^ 2 / 6) := by rw [mul_neg]; linarith
    nlinarith [sq_nonneg (s.1 - 2 * u₀)]
  · have hs' : 3 * u₀ < s.1 := not_le.mp hs
    have hterm : s.1⁻¹ * -(u₀ ^ 3 / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr s.2.le) (neg_nonpos.mpr hε.le)
    nlinarith [sq_nonneg u₀, mul_nonneg (by linarith : 0 ≤ s.1 - 3 * u₀)
      (by linarith : 0 ≤ s.1 - u₀)]

private lemma primal_norm_lower_bound
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hy0 : y 0 = counterexampleY0)
    (hsol : IsDualSubgradientFlowSol counterexampleJ counterexampleA counterexampleFDelta x y) :
    let T₀ : ℝ := (1 / 4 : ℝ) * Real.log 5
    let T₁ : ℝ := (1 / 4 : ℝ) * Real.log (5 / 2)
    ∀ t ∈ Ico T₁ T₀, (1 / 18 : ℝ) * (T₀ - t)⁻¹ ≤ ‖x t‖ := by
  intro T₀ T₁ t ht
  have ht_Icc : t ∈ Icc 0 T₀ :=
    ⟨((mul_pos (by norm_num) (Real.log_pos (by norm_num)) : 0 < T₁).trans_le ht.1).le, ht.2.le⟩
  have hyt : y t = exactDualCurve t := dualSubgradientFlow_eq_exactDualCurve hy0 hsol ht_Icc
  set u₀ : ℝ := -(y t 0); let w : ℝ := 4 * (T₀ - t)
  have hw_pos : 0 < w := by dsimp [w]; linarith [ht.2]
  have hw_log2 : w ≤ Real.log 2 := by
    have hlog : Real.log 5 - Real.log (5 / 2) = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    dsimp [w, T₀, T₁] at ht ⊢; linarith [ht.1]
  have hw_le_one : w ≤ 1 :=
    hw_log2.trans (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hu₀_eq : u₀ = (Real.exp w - 1) / 4 := by
    rw [show w = Real.log 5 + (-4 * t) by dsimp [w, T₀]; ring, Real.exp_add,
      Real.exp_log (by norm_num)]
    dsimp [u₀]; rw [hyt]; dsimp [exactDualCurve, exactUnit]; rw [mul_one]; ring
  have hu₀_pos : 0 < u₀ := by rw [hu₀_eq]; linarith [Real.one_lt_exp_iff.mpr hw_pos]
  have hu₀_half : u₀ ≤ 1 / 2 := by
    rw [hu₀_eq]; linarith [(Real.exp_le_exp.mpr hw_log2).trans_eq (Real.exp_log (by norm_num))]
  have hu₀_lin : u₀ ≤ 3 * (T₀ - t) := by
    have hexp_bd := Real.exp_bound' hw_pos.le hw_le_one (n := 1) Nat.one_pos
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.factorial_one, mul_one] at hexp_bd
    rw [hu₀_eq]; dsimp [w] at hexp_bd; linarith
  let ε : ℝ := u₀ ^ 3 / 2
  have hsub := hsol.primal_mem t ht_Icc.1
  rw [biconjugate_counterexampleDual, neg_adjoint_counterexampleA,
    show -y t 0 = u₀ from rfl] at hsub
  have hineq := TauCeti.add_le_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
    hsub (WithLp.toLp 2 ![u₀, -ε])
  rw [counterexampleDual_axis u₀, ite_eq_left_iff.mpr fun h ↦ False.elim (h hu₀_pos)] at hineq
  have hinner_eq : ((2 * u₀ ^ 2 : ℝ) : EReal) + ((innerₗ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![u₀, -ε] - WithLp.toLp 2 ![u₀, 0]) (x t) : ℝ) : EReal) =
      ((2 * u₀ ^ 2 - ε * x t 1 : ℝ) : EReal) := by
    simp only [innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← EReal.coe_add]; congr 1; ring
  rw [hinner_eq] at hineq
  have hε_sq : (u₀ ^ 3 / 2) ^ 2 ≤ u₀ ^ 2 / 12 := by
    nlinarith [sq_nonneg u₀, pow_le_pow_left₀ hu₀_pos.le hu₀_half 4,
      show (u₀ ^ 3 / 2) ^ 2 = u₀ ^ 2 * (u₀ ^ 4 / 4) by ring]
  have hchain := EReal.coe_le_coe_iff.mp (hineq.trans (counterexampleDual_pert_le hu₀_pos))
  dsimp [ε] at hchain
  have hx1_ge : 1 / (6 * u₀) ≤ x t 1 := by
    rw [show 1 / (6 * u₀) = (u₀ ^ 2 / 12) / (u₀ ^ 3 / 2) by field_simp; ring,
      div_le_iff₀ (by positivity)]; linarith
  have hinv_le : (1 / 18 : ℝ) * (T₀ - t)⁻¹ ≤ 1 / (6 * u₀) := by
    rw [one_div, one_div, ← mul_inv, mul_comm (18 : ℝ)]
    exact inv_anti₀ (by positivity) (by linarith)
  have habs_le : |x t 1| ≤ ‖x t‖ := (abs_le_of_sq_le_sq' (by
    rw [sq_abs, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (x t 0)])
    (norm_nonneg _)).2
  exact hinv_le.trans (hx1_ge.trans ((le_abs_self _).trans habs_le))

/-- **Non-integrability counterexample without coercivity**: there exist a proper, convex, lower
semicontinuous regularizer `J` on `ℝ²`, a projection `A : ℝ² →L[ℝ] ℝ¹`, exact datum `f = 0`, noisy
datum `f^δ = -1` (`δ = 1`), and initial dual point `y₀ = -1` satisfying all standing regularity,
KKT, noise, dual chain-rule, and initial subdifferential assumptions, yet admitting no global dual
subgradient flow trajectory `(x, y)` with locally Bochner-integrable `x` and `y(0) = y₀`. -/
theorem counterexample_no_integrable_primal_trajectory :
    IsProperConvexLsc counterexampleJ ∧
    IsPrimalDualSol counterexampleJ counterexampleA counterexampleF 0 0 ∧
    NoiseBound counterexampleF counterexampleFDelta 1 ∧
    HasDualChainRule counterexampleJ counterexampleA ∧
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (inexactDual counterexampleJ counterexampleA counterexampleFDelta)
      counterexampleY0).Nonempty ∧
    ¬ ∃ (x : ℝ → EuclideanSpace ℝ (Fin 2)) (y : ℝ → EuclideanSpace ℝ (Fin 1)),
      y 0 = counterexampleY0 ∧
      IsDualSubgradientFlowSol counterexampleJ counterexampleA counterexampleFDelta x y := by
  refine ⟨counterexampleJ_isProperConvexLsc, counterexample_isPrimalDualSol,
    counterexample_noiseBound, counterexample_hasDualChainRule,
    counterexample_inexactDual_subgrad_nonempty, ?_⟩
  rintro ⟨x, y, hy0, hsol⟩
  let T₀ : ℝ := (1 / 4 : ℝ) * Real.log 5; let T₁ : ℝ := (1 / 4 : ℝ) * Real.log (5 / 2)
  have hT₀ : 0 < T₀ := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hT₁ : 0 < T₁ := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hsub_pos_T1 : 0 < T₀ - T₁ := sub_pos.mpr
    (mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num))
  have h_lower := primal_norm_lower_bound hy0 hsol
  let M : ℝ := ∫ t in Icc 0 T₀, ‖x t‖
  have hM_nonneg : 0 ≤ M := setIntegral_nonneg measurableSet_Icc fun t _ ↦ norm_nonneg (x t)
  let a : ℝ := T₀ - (T₀ - T₁) * Real.exp (-(18 * M + 1))
  have hexp_pos : 0 < Real.exp (-(18 * M + 1)) := Real.exp_pos _
  have hexp_lt_one : Real.exp (-(18 * M + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ha_lt : a < T₀ := by dsimp [a]; nlinarith
  have hT1_lt_a : T₁ < a := by dsimp [a]; nlinarith
  have h_int_norm : IntervalIntegrable (fun t ↦ ‖x t‖) volume T₁ a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT1_lt_a.le).mpr
      (IntegrableOn.mono_set (hsol.integrable_x T₀ hT₀.le).norm (Icc_subset_Icc hT₁.le ha_lt.le))
  have hcont0 : ContinuousOn (fun t ↦ (T₀ - t)⁻¹) (Icc T₁ a) :=
    (continuous_const.sub continuous_id).continuousOn.inv₀
      fun t ht ↦ sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt ht.2 ha_lt))
  have h_int_inv : IntervalIntegrable (fun t ↦ (1 / 18 : ℝ) * (T₀ - t)⁻¹) volume T₁ a :=
    (hcont0.const_mul (1 / 18)).intervalIntegrable_of_Icc hT1_lt_a.le
  have h_mono : ∫ t in T₁..a, (1 / 18 : ℝ) * (T₀ - t)⁻¹ ≤ ∫ t in T₁..a, ‖x t‖ :=
    intervalIntegral.integral_mono_on_of_le_Ioo hT1_lt_a.le h_int_inv h_int_norm
      fun t ht ↦ h_lower t ⟨ht.1.le, ht.2.trans ha_lt⟩
  have h_le_M : ∫ t in T₁..a, ‖x t‖ ≤ M := by
    rw [intervalIntegral.integral_of_le hT1_lt_a.le]
    exact setIntegral_mono_set (hsol.integrable_x T₀ hT₀.le).norm
      (Filter.Eventually.of_forall fun t ↦ norm_nonneg (x t))
      (Filter.Eventually.of_forall fun t ht ↦
        Icc_subset_Icc hT₁.le ha_lt.le (Ioc_subset_Icc_self ht))
  have h_exact_int : ∫ t in T₁..a, (1 / 18 : ℝ) * (T₀ - t)⁻¹ = M + 1 / 18 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u⁻¹) T₀,
      integral_inv_of_pos (sub_pos.mpr ha_lt) hsub_pos_T1,
      show (T₀ - T₁) / (T₀ - a) = Real.exp (18 * M + 1) by
        dsimp [a]; rw [sub_sub_cancel, div_mul_cancel_left₀ hsub_pos_T1.ne', Real.exp_neg, inv_inv],
      Real.log_exp]; ring
  linarith

end MainResults

end Papers.arxiv_2305_06682
