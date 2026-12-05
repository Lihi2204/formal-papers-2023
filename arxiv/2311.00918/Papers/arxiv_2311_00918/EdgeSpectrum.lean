module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, Xiaowen Zhu, "Topological
   Edge Spectrum Along Curved Interfaces", arXiv:2311.00918, https://arxiv.org/abs/2311.00918,
   DOI: https://doi.org/10.1093/imrn/rnae212. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00918.BulkConductanceInt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local Stability of Bulk Conductance and Emergence of Edge Spectrum

This module proves switch-shift invariance (`\label{prop:1}`) and lattice translation conjugation
invariance of the bulk Hall conductance, local stability of the bulk conductance (`\label{prop:2}`),
quantitative $\delta$-density of the edge spectrum (`\label{thm:2}`), and emergence of edge
spectrum filling the bulk gap (`\label{thm:1}`) under standard Lean axioms.

## Main declarations

- `bulkConductance_eq_switch_shift`, `bulkConductance_conj_translateOp`: independence of
  $\sigma(H, \lambda)$ from the switch center (`\label{prop:1}`) and lattice translation
  conjugation invariance (`main2.tex:661-671`).
- `exists_const_norm_bulkConductance_sub_le_dim`, `proposition2`: local stability of
  $\sigma(H_1, \lambda) - \sigma(H_2, \lambda)$ (`\label{prop:2}`), both with explicit
  fiber-dimension factor $d$ and in fixed-dimension form.
- `theorem2`: quantitative $\alpha \frac{\ln R}{R}$-density of $\Sigma(H_e) \cap \mathcal{G}$
  within $\mathcal{G}$ when $\mathrm{Fr}(\Omega), \mathrm{Fr}(\Omega^c) \ge R$ (`\label{thm:2}`),
  for fixed ambient fiber dimension $d$ ($\alpha, R_0$ depending on $\nu$ and $d$).
- `theorem1_of_volume_pos`, `theorem1`: full gap-filling edge spectrum
  $\mathcal{G} \subseteq \Sigma(H_e)$ when $\mathrm{Fr}(\Omega) = \mathrm{Fr}(\Omega^c) = \infty$
  (`\label{thm:1}`), covering both positive-length and degenerate singleton gaps.

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2311.00918`):
- Section 1.3 (`\label{thm:1}`, `\label{thm:2}`): `theorem1`, `theorem1_of_volume_pos`, `theorem2`.
- Section 2 (`\label{prop:2}`, proof of `\label{thm:2}`):
  `exists_const_norm_bulkConductance_sub_le_dim`, `proposition2`, `theorem2`.
- Section 3.4 (`\label{prop:1}`, `main2.tex:653-697`): `bulkConductance_eq_switch_shift`,
  `bulkConductance_conj_translateOp`, `exists_const_norm_bulkConductance_sub_le_dim`.

## Formalization notes

- Proposition 1 (`proposition2`) and Theorem 2 (`main2.tex:210-214`): when
  constants are required to be independent of $d$, Proposition 1 inherits the explicit
  fiber-dimension factor $d$ from Proposition 3 (`exists_const_norm_bulkConductance_sub_le_dim`),
  so with $d$ fixed as part of the ambient Hilbert space $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$,
  `proposition2` and `theorem2` fix `{d : ℕ}` outside `∃`, yielding $(\nu, d)$-dependent
  constants (and $\nu$-only constants at $d = 1$).
- Proof of Theorem 2 (`main2.tex:364-370`): omits $\ln$ in $\exp(-\tfrac{25}{4} R)$ at line 366
  and omits $\nu^{-1/2}$ at line 370; replacing $\alpha = 300 C$ by $\alpha = 1200 C$ and
  $r = R/8$ by $r = R/16$ gives $\exp(-\tfrac{25}{2} \ln R) = R^{-25/2}$ cleanly.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00918

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### 1. Switch-Shift and Translation Conjugation Invariance (`\label{prop:1}`) -/

private lemma exists_assumption4_of_notMem_spectrum {d : ℕ} {ν : ℝ}
    {H : LatticeL2 d →L[ℂ] LatticeL2 d} (hsa : IsSelfAdjoint H) (hsr : IsShortRange ν H)
    {lam : ℝ} (hlam : lam ∉ spectrum ℝ H) :
    ∃ δ : ℝ, Assumption4 ν H lam δ := by
  have hopen : IsOpen (spectrum ℝ H)ᶜ := (spectrum.isClosed H).isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen lam hlam
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hdisj : Disjoint (Set.Ioo (lam - δ) (lam + δ)) (spectrum ℝ H) := by
    rw [Set.disjoint_left]
    intro x hx
    have hx_ball : x ∈ Metric.ball lam ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      constructor <;> linarith [hx.1, hx.2]
    exact hball hx_ball
  exact ⟨δ, ⟨hsa, hsr, ⟨hδ0, hδ1⟩, hdisj⟩⟩

private lemma spectralProj_exp_decay_of_assumption4 {d : ℕ} {ν : ℝ}
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) {H : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ : ℝ}
    (hA4 : Assumption4 ν H lam δ) :
    0 < 32 / (ν ^ 4 * δ) ∧ (ν ^ 4 * δ / 64) ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ x y : ℤ × ℤ, ‖opBlock (spectralProj H lam) x y‖ ≤
        (32 / (ν ^ 4 * δ)) * Real.exp (-2 * (ν ^ 4 * δ / 64) * l1Dist x y) := by
  have hν0 : 0 < ν := hν.1
  have hν1 : ν ≤ 1 := hν.2
  have hδ0 : 0 < δ := hA4.δ_mem.1
  have hδ1 : δ ≤ 1 := hA4.δ_mem.2.le
  refine ⟨by positivity, ⟨by positivity, ?_⟩, fun x y ↦ ?_⟩
  · have hν4 : ν ^ 4 ≤ 1 := pow_le_one₀ hν0.le hν1
    have hmul : ν ^ 4 * δ ≤ 1 := (mul_le_of_le_one_right (pow_nonneg hν0.le 4) hδ1).trans hν4
    linarith
  · simpa only [show -2 * (ν ^ 4 * δ / 64) = -(ν ^ 4 * δ / 32) by ring] using
      norm_opBlock_spectralProj_le_of_assumption4 hν hA4 x y

private lemma mem_traceClass_bulkConductanceOpWith {d : ℕ} {ν : ℝ}
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) {H : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ : ℝ}
    (hA4 : Assumption4 ν H lam δ) (n : ℤ × ℤ) :
    bulkConductanceOpWith H lam n ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (LatticeL2 d) (LatticeL2 d)).finiteSubmodule := by
  obtain ⟨hC, hβ, hP⟩ := spectralProj_exp_decay_of_assumption4 hν hA4
  rw [bulkConductanceOpWith_def]
  exact (operatorTrace_proj_comm_switch_eq_of_exp_decay
    (isStarProjection_spectralProj H lam) ⟨_, hC, _, hβ, hP⟩ n).1

private lemma mem_traceClass_bulkConductanceOp {d : ℕ} {ν : ℝ}
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) {H : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ : ℝ}
    (hA4 : Assumption4 ν H lam δ) :
    bulkConductanceOp H lam ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (LatticeL2 d) (LatticeL2 d)).finiteSubmodule := by
  have h := mem_traceClass_bulkConductanceOpWith hν hA4 0
  rwa [bulkConductanceOpWith_def, Prod.fst_zero, Prod.snd_zero, ← bulkConductanceOp_def] at h

/-- Switch-translation invariance (`\label{prop:1}`): for a self-adjoint $\nu$-short-range
Hamiltonian $H$ and an insulating energy $\lambda \notin \Sigma(H)$, the bulk Hall conductance
$\sigma(H, \lambda)$ is independent of the switch center $\mathbf{n} \in \mathbb{Z}^2$. -/
theorem bulkConductance_eq_switch_shift {d : ℕ} {ν : ℝ} (hν : ν ∈ Set.Ioc (0 : ℝ) 1)
    {H : LatticeL2 d →L[ℂ] LatticeL2 d} (hsa : IsSelfAdjoint H) (hsr : IsShortRange ν H)
    {lam : ℝ} (hlam : lam ∉ spectrum ℝ H) (n : ℤ × ℤ) :
    bulkConductance H lam =
      (-2 * (Real.pi : ℂ) * Complex.I) * (bulkConductanceOpWith H lam n).operatorTrace := by
  obtain ⟨δ, hA4⟩ := exists_assumption4_of_notMem_spectrum hsa hsr hlam
  obtain ⟨hC, hβ, hP⟩ := spectralProj_exp_decay_of_assumption4 hν hA4
  have heq := (operatorTrace_proj_comm_switch_eq_of_exp_decay
    (isStarProjection_spectralProj H lam) ⟨_, hC, _, hβ, hP⟩ n).2
  rw [bulkConductance_def, bulkConductanceOp_def, bulkConductanceOpWith_def, heq]

/-- Translation conjugation invariance of the bulk Hall conductance (`main2.tex:661-671`):
$\sigma(H, \lambda) = \sigma(T_{\mathbf{n}}^* H T_{\mathbf{n}}, \lambda)$ for every shift
$\mathbf{n} \in \mathbb{Z}^2$. -/
theorem bulkConductance_conj_translateOp {d : ℕ} {ν : ℝ} (hν : ν ∈ Set.Ioc (0 : ℝ) 1)
    {H : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ : ℝ} (hA4 : Assumption4 ν H lam δ) (n : ℤ × ℤ) :
    bulkConductance H lam =
      bulkConductance (adjoint (translateOp d n) * H * translateOp d n) lam := by
  let T := translateOp d n
  let Tstar := adjoint (translateOp d n)
  let H' := Tstar * H * T
  have hA4' : Assumption4 ν H' lam δ := assumption4_conj_translateOp n hA4
  have hlam_not : lam ∉ spectrum ℝ H :=
    Set.disjoint_left.1 hA4.gap_disjoint ⟨sub_lt_self lam hA4.δ_mem.1,
      lt_add_of_pos_right lam hA4.δ_mem.1⟩
  have hT_mul : T * Tstar = 1 := translateOp_mul_adjoint d n
  have hTstar_mul : Tstar * T = 1 := adjoint_mul_translateOp d n
  have hconj_mul (X Y : LatticeL2 d →L[ℂ] LatticeL2 d) :
      (T * X * Tstar) * (T * Y * Tstar) = T * (X * Y) * Tstar := by
    calc (T * X * Tstar) * (T * Y * Tstar)
        = T * X * (Tstar * T) * Y * Tstar := by simp only [mul_assoc]
      _ = T * (X * Y) * Tstar := by rw [hTstar_mul, mul_one]; simp only [mul_assoc]
  have hconj_comm (X Y : LatticeL2 d →L[ℂ] LatticeL2 d) :
      T * opComm X Y * Tstar = opComm (T * X * Tstar) (T * Y * Tstar) := by
    simp only [opComm_def, mul_sub, sub_mul, hconj_mul]
  have hconj_P : T * spectralProj H' lam * Tstar = spectralProj H lam := by
    rw [← spectralProj_conj_translateOp n H lam]
    calc T * (Tstar * spectralProj H lam * T) * Tstar
        = (T * Tstar) * spectralProj H lam * (T * Tstar) := by simp only [mul_assoc]
      _ = spectralProj H lam := by rw [hT_mul, one_mul, mul_one]
  have hconj_s1 : T * switchOp₁ d 0 * Tstar = switchOp₁ d n.1 := by
    simpa only [zero_add] using conj_translateOp_switchOp₁ d n 0
  have hconj_s2 : T * switchOp₂ d 0 * Tstar = switchOp₂ d n.2 := by
    simpa only [zero_add] using conj_translateOp_switchOp₂ d n 0
  have hop_eq : T * bulkConductanceOp H' lam * Tstar = bulkConductanceOpWith H lam n := by
    rw [bulkConductanceOp_def, bulkConductanceOpWith_def, ← hconj_mul, hconj_comm, hconj_comm,
      hconj_comm, hconj_P, hconj_s1, hconj_s2]
  have htc := mem_traceClass_bulkConductanceOp hν hA4'
  have htr_cyc : (bulkConductanceOpWith H lam n).operatorTrace =
      (bulkConductanceOp H' lam).operatorTrace := by
    rw [← hop_eq]
    have hBT : bulkConductanceOp H' lam * Tstar ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (LatticeL2 d) (LatticeL2 d)).finiteSubmodule :=
      (TauCeti.OperatorIdealFamily.traceClass ℂ).comp_right_mem_finiteSubmodule htc Tstar
    rw [mul_assoc, ContinuousLinearMap.mul_def T (bulkConductanceOp H' lam * Tstar)]
    refine (ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hBT T).trans ?_
    rw [← ContinuousLinearMap.mul_def, mul_assoc, hTstar_mul, mul_one]
  rw [bulkConductance_eq_switch_shift hν hA4.isSelfAdjoint hA4.isShortRange hlam_not n,
    htr_cyc, bulkConductance_def]

/-! ### 2. Local Stability of Bulk Conductance (`\label{prop:2}`) -/

private lemma opComm_sub_left {d : ℕ} (A B C : LatticeL2 d →L[ℂ] LatticeL2 d) :
    opComm (A - B) C = opComm A C - opComm B C := by
  simp only [opComm_def]; noncomm_ring

private lemma tripleOp_telescope {d : ℕ} (P₁ P₂ S₁ S₂ : LatticeL2 d →L[ℂ] LatticeL2 d) :
    P₁ * opComm (opComm P₁ S₁) (opComm P₁ S₂) - P₂ * opComm (opComm P₂ S₁) (opComm P₂ S₂) =
      (P₁ - P₂) * opComm (opComm P₁ S₁) (opComm P₁ S₂) +
        P₂ * opComm (opComm (P₁ - P₂) S₁) (opComm P₁ S₂) +
        P₂ * opComm (opComm P₂ S₁) (opComm (P₁ - P₂) S₂) := by
  simp only [opComm_def]; noncomm_ring

private lemma traceClass_and_norm_operatorTrace_trilinear_le {d : ℕ} {ε C r β : ℝ}
    (hε : 0 < ε) (hC : 0 < C) (hr : 0 < r) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (A₀ A₁ A₂ : LatticeL2 d →L[ℂ] LatticeL2 d)
    (h0 : ∀ x y : ℤ × ℤ, ‖opBlock A₀ x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (h1 : ∀ x y : ℤ × ℤ, ‖opBlock A₁ x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (h2 : ∀ x y : ℤ × ℤ, ‖opBlock A₂ x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (hloc : (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₀ x y‖ ≤ C * ε) ∨
      (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₁ x y‖ ≤ C * ε) ∨
      (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₂ x y‖ ≤ C * ε)) :
    let T := A₀ * opComm (opComm A₁ (switchOp₁ d 0)) (opComm A₂ (switchOp₂ d 0))
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (LatticeL2 d) (LatticeL2 d)).finiteSubmodule ∧
      ‖T.operatorTrace‖ ≤
        2 * ((d : ℝ) * C ^ 3 * (2 ^ 16 / β ^ 6) * (Real.exp (-β * r) + Real.sqrt ε)) := by
  intro T
  have h1_res := traceClass_and_norm_operatorTrace_triple_le hε hC hr hβ A₀ A₁ A₂ h0 h1 h2 hloc
  have h2_res := traceClass_and_norm_operatorTrace_triple_swap_le hε hC hr hβ A₀ A₁ A₂ h0 h1 h2 hloc
  have hT_eq : T = A₀ * opComm A₁ (switchOp₁ d 0) * opComm A₂ (switchOp₂ d 0) -
      A₀ * opComm A₂ (switchOp₂ d 0) * opComm A₁ (switchOp₁ d 0) := by
    dsimp only [T]; rw [opComm_def (opComm A₁ _), mul_sub, ← mul_assoc, ← mul_assoc]
  refine ⟨by rw [hT_eq]; exact Submodule.sub_mem _ h1_res.1 h2_res.1, ?_⟩
  let b := (exists_hilbertBasis ℂ (LatticeL2 d)).choose_spec.choose
  have hs1 := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass h1_res.1 b
  have hs2 := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass h2_res.1 b
  rw [hT_eq, ContinuousLinearMap.operatorTrace_sub hs1 hs2]
  exact (norm_sub_le _ _).trans (by linarith [h1_res.2, h2_res.2])

private lemma norm_bulkConductance_sub_le_zero {d : ℕ} {ν : ℝ} (hν : ν ∈ Set.Ioc (0 : ℝ) 1)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {H₁ H₂ : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ : ℝ}
    (hA4₁ : Assumption4 ν H₁ lam δ) (hA4₂ : Assumption4 ν H₂ lam δ)
    (hclose : ∀ x ∈ l1Ball 0 (4 * r), ∀ y ∈ l1Ball 0 (4 * r), ‖opBlock (H₁ - H₂) x y‖ ≤ ε) :
    let C₁ : ℝ := 32 / ν ^ 4
    let C₂ : ℝ := 2 ^ 35 / ν ^ 20
    let K₁ : ℝ := 12 * Real.pi * 2 ^ 16 * (2 * C₁) ^ 9
    let C : ℝ := 2 * K₁ * Real.sqrt (C₂ / (2 * C₁))
    ‖bulkConductance H₁ lam - bulkConductance H₂ lam‖ ≤
      (d : ℝ) * (C / δ ^ 12) * (Real.exp (-(δ * r / (2 * C))) + Real.sqrt ε) := by
  intro C₁ C₂ K₁ C
  have hν0 : 0 < ν := hν.1
  have hν1 : ν ≤ 1 := hν.2
  have hδ0 : 0 < δ := hA4₁.δ_mem.1
  have hδ1 : δ < 1 := hA4₁.δ_mem.2
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  have hK₁_pos : 0 < K₁ := by have := Real.pi_pos; dsimp [K₁]; positivity
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let Cp : ℝ := 2 * C₁ / δ
  let β : ℝ := δ / (2 * C₁)
  let εp : ℝ := (C₂ / (2 * C₁ * δ ^ 5)) * (Real.exp (-(δ * r / C₁)) + ε)
  have hCp_pos : 0 < Cp := by dsimp [Cp]; positivity
  have hβ_mem : β ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨by dsimp [β]; positivity, ?_⟩
    have hν4 : ν ^ 4 ≤ 1 := pow_le_one₀ hν0.le hν1
    have hmul : ν ^ 4 * δ ≤ 1 := (mul_le_of_le_one_right (pow_nonneg hν0.le 4) hδ1.le).trans hν4
    dsimp [β, C₁]
    rw [show δ / (2 * (32 / ν ^ 4)) = ν ^ 4 * δ / 64 by field_simp; norm_num]
    linarith
  have hεp_pos : 0 < εp := by dsimp [εp]; positivity
  let P₁ := spectralProj H₁ lam
  let P₂ := spectralProj H₂ lam
  have hP_bd {H : LatticeL2 d →L[ℂ] LatticeL2 d} (hA4 : Assumption4 ν H lam δ) (x y : ℤ × ℤ) :
      ‖opBlock (spectralProj H lam) x y‖ ≤ (C₁ / δ) * Real.exp (-2 * β * l1Dist x y) := by
    have h := norm_opBlock_spectralProj_le_of_assumption4 hν hA4 x y
    have h1 : 32 / (ν ^ 4 * δ) = C₁ / δ := by dsimp [C₁]; ring
    have h2 : -(ν ^ 4 * δ / 32) = -2 * β := by dsimp [β, C₁]; field_simp
    simpa only [h1, h2] using h
  have hC₁_div_le : C₁ / δ ≤ Cp := by
    dsimp [Cp]
    rw [show 2 * C₁ / δ = 2 * (C₁ / δ) by ring]
    linarith [show 0 ≤ C₁ / δ by positivity]
  have hP₁_gl (x y : ℤ × ℤ) : ‖opBlock P₁ x y‖ ≤ Cp * Real.exp (-2 * β * l1Dist x y) :=
    (hP_bd hA4₁ x y).trans (mul_le_mul_of_nonneg_right hC₁_div_le (Real.exp_pos _).le)
  have hP₂_gl (x y : ℤ × ℤ) : ‖opBlock P₂ x y‖ ≤ Cp * Real.exp (-2 * β * l1Dist x y) :=
    (hP_bd hA4₂ x y).trans (mul_le_mul_of_nonneg_right hC₁_div_le (Real.exp_pos _).le)
  have hΔ_gl (x y : ℤ × ℤ) : ‖opBlock (P₁ - P₂) x y‖ ≤ Cp * Real.exp (-2 * β * l1Dist x y) := by
    rw [opBlock_sub]
    refine (norm_sub_le _ _).trans ?_
    have hsum := add_le_add (hP_bd hA4₁ x y) (hP_bd hA4₂ x y)
    refine hsum.trans_eq ?_
    dsimp [Cp]; ring
  have hΔ_loc : ∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r),
      ‖opBlock (P₁ - P₂) x y‖ ≤ Cp * εp := by
    intro x hx y hy
    have h := norm_opBlock_spectralProj_sub_le_of_assumption4 hν hr hε hA4₁ hA4₂ hclose hx hy
    refine h.trans_eq ?_
    dsimp [Cp, εp, C₂, C₁]
    field_simp [hν0.ne', hδ0.ne']
  have ht1 := traceClass_and_norm_operatorTrace_trilinear_le hεp_pos hCp_pos hr hβ_mem
    (P₁ - P₂) P₁ P₁ hΔ_gl hP₁_gl hP₁_gl (Or.inl hΔ_loc)
  have ht2 := traceClass_and_norm_operatorTrace_trilinear_le hεp_pos hCp_pos hr hβ_mem
    P₂ (P₁ - P₂) P₁ hP₂_gl hΔ_gl hP₁_gl (Or.inr (Or.inl hΔ_loc))
  have ht3 := traceClass_and_norm_operatorTrace_trilinear_le hεp_pos hCp_pos hr hβ_mem
    P₂ P₂ (P₁ - P₂) hP₂_gl hP₂_gl hΔ_gl (Or.inr (Or.inr hΔ_loc))
  have hB₁_tc := mem_traceClass_bulkConductanceOp hν hA4₁
  have hB₂_tc := mem_traceClass_bulkConductanceOp hν hA4₂
  let b := (exists_hilbertBasis ℂ (LatticeL2 d)).choose_spec.choose
  have hB₁_hs := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hB₁_tc b
  have hB₂_hs := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hB₂_tc b
  have hT₁_hs := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass ht1.1 b
  have hT₂_hs := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass ht2.1 b
  have hT₃_hs := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass ht3.1 b
  have hT₁₂_hs := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
    (Submodule.add_mem _ ht1.1 ht2.1) b
  have hdiff_op : bulkConductanceOp H₁ lam - bulkConductanceOp H₂ lam =
      (P₁ - P₂) * opComm (opComm P₁ (switchOp₁ d 0)) (opComm P₁ (switchOp₂ d 0)) +
        P₂ * opComm (opComm (P₁ - P₂) (switchOp₁ d 0)) (opComm P₁ (switchOp₂ d 0)) +
        P₂ * opComm (opComm P₂ (switchOp₁ d 0)) (opComm (P₁ - P₂) (switchOp₂ d 0)) := by
    rw [bulkConductanceOp_def, bulkConductanceOp_def]
    exact tripleOp_telescope P₁ P₂ (switchOp₁ d 0) (switchOp₂ d 0)
  have htr_diff :
      (bulkConductanceOp H₁ lam).operatorTrace - (bulkConductanceOp H₂ lam).operatorTrace =
        ((P₁ - P₂) * opComm (opComm P₁ (switchOp₁ d 0))
            (opComm P₁ (switchOp₂ d 0))).operatorTrace +
          (P₂ * opComm (opComm (P₁ - P₂) (switchOp₁ d 0))
            (opComm P₁ (switchOp₂ d 0))).operatorTrace +
          (P₂ * opComm (opComm P₂ (switchOp₁ d 0))
            (opComm (P₁ - P₂) (switchOp₂ d 0))).operatorTrace := by
    rw [← ContinuousLinearMap.operatorTrace_sub hB₁_hs hB₂_hs, hdiff_op,
      ContinuousLinearMap.operatorTrace_add hT₁₂_hs hT₃_hs,
      ContinuousLinearMap.operatorTrace_add hT₁_hs hT₂_hs]
  have hpi_norm : ‖-2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hnorm_raw : ‖bulkConductance H₁ lam - bulkConductance H₂ lam‖ ≤
      (d : ℝ) * (K₁ / δ ^ 9) * (Real.exp (-β * r) + Real.sqrt εp) := by
    rw [bulkConductance_def, bulkConductance_def, ← mul_sub, norm_mul, hpi_norm, htr_diff]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ht1.2 ht2.2)) ht3.2))
      (by have := Real.pi_pos; positivity : 0 ≤ 2 * Real.pi)).trans_eq ?_
    dsimp [K₁, Cp, β]
    field_simp [hδ0.ne', hC₁_pos.ne']
    ring
  have hsqrt_exp : Real.sqrt (Real.exp (-(δ * r / C₁))) = Real.exp (-β * r) := by
    rw [← Real.sqrt_sq (Real.exp_pos (-β * r)).le, sq, ← Real.exp_add]
    congr 2; dsimp [β]; ring
  have hsqrt_sum : Real.sqrt (Real.exp (-(δ * r / C₁)) + ε) ≤ Real.exp (-β * r) + Real.sqrt ε := by
    rw [← hsqrt_exp]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have ha := Real.sq_sqrt (Real.exp_pos (-(δ * r / C₁))).le
    have hb := Real.sq_sqrt hε.le
    have hsa := Real.sqrt_nonneg (Real.exp (-(δ * r / C₁)))
    have hsb := Real.sqrt_nonneg ε
    nlinarith
  have hδ3_le_sqrt : δ ^ 3 ≤ Real.sqrt (δ ^ 5) := by
    rw [← Real.sqrt_sq (pow_nonneg hδ0.le 3)]
    refine Real.sqrt_le_sqrt ?_
    rw [← pow_mul, show 3 * 2 = 5 + 1 by rfl, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hδ0.le 5) hδ1.le
  have hinv_sqrt_δ : (Real.sqrt (δ ^ 5))⁻¹ ≤ 1 / δ ^ 3 := by
    rw [one_div]; exact inv_anti₀ (pow_pos hδ0 3) hδ3_le_sqrt
  have hC₂_ge : 1 ≤ C₂ / (2 * C₁) := by
    rw [one_le_div (by positivity)]
    have hν20 : ν ^ 20 ≤ ν ^ 4 := by
      rw [show (20 : ℕ) = 4 + 16 by rfl, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hν0.le 4) (pow_le_one₀ hν0.le hν1)
    dsimp [C₁, C₂]
    rw [show 2 * (32 / ν ^ 4) = 64 / ν ^ 4 by ring,
      div_le_div_iff₀ (pow_pos hν0 4) (pow_pos hν0 20)]
    calc 64 * ν ^ 20 ≤ 64 * ν ^ 4 := by gcongr
      _ ≤ 2 ^ 35 * ν ^ 4 := by gcongr; norm_num
  have hsqrt_C₂_ge : 1 ≤ Real.sqrt (C₂ / (2 * C₁)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hC₂_ge
  have hδ3_inv_ge : 1 ≤ 1 / δ ^ 3 :=
    (one_le_div (pow_pos hδ0 3)).2 (pow_le_one₀ hδ0.le hδ1.le)
  have hεp_sqrt_le : Real.sqrt εp ≤
      (Real.sqrt (C₂ / (2 * C₁)) / δ ^ 3) * (Real.exp (-β * r) + Real.sqrt ε) := by
    dsimp [εp]
    rw [show C₂ / (2 * C₁ * δ ^ 5) = (C₂ / (2 * C₁)) / δ ^ 5 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), div_eq_mul_inv (Real.sqrt _)]
    calc Real.sqrt (C₂ / (2 * C₁)) * (Real.sqrt (δ ^ 5))⁻¹ *
          Real.sqrt (Real.exp (-(δ * r / C₁)) + ε)
        ≤ Real.sqrt (C₂ / (2 * C₁)) * (1 / δ ^ 3) * (Real.exp (-β * r) + Real.sqrt ε) := by
          gcongr
      _ = (Real.sqrt (C₂ / (2 * C₁)) / δ ^ 3) * (Real.exp (-β * r) + Real.sqrt ε) := by ring
  have hcoef_ge1 : 1 ≤ Real.sqrt (C₂ / (2 * C₁)) / δ ^ 3 := by
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ Real.sqrt (C₂ / (2 * C₁)) * (1 / δ ^ 3) :=
          mul_le_mul hsqrt_C₂_ge hδ3_inv_ge zero_le_one (by positivity)
      _ = Real.sqrt (C₂ / (2 * C₁)) / δ ^ 3 := by ring
  have htail_le : Real.exp (-β * r) + Real.sqrt εp ≤
      (2 * Real.sqrt (C₂ / (2 * C₁)) / δ ^ 3) * (Real.exp (-β * r) + Real.sqrt ε) := by
    have h1 : Real.exp (-β * r) ≤
        (Real.sqrt (C₂ / (2 * C₁)) / δ ^ 3) * (Real.exp (-β * r) + Real.sqrt ε) := by
      calc Real.exp (-β * r) = 1 * Real.exp (-β * r) := (one_mul _).symm
        _ ≤ (Real.sqrt (C₂ / (2 * C₁)) / δ ^ 3) * Real.exp (-β * r) := by gcongr
        _ ≤ (Real.sqrt (C₂ / (2 * C₁)) / δ ^ 3) * (Real.exp (-β * r) + Real.sqrt ε) := by
            gcongr; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    calc Real.exp (-β * r) + Real.sqrt εp
        ≤ (Real.sqrt (C₂ / (2 * C₁)) / δ ^ 3) * (Real.exp (-β * r) + Real.sqrt ε) +
            (Real.sqrt (C₂ / (2 * C₁)) / δ ^ 3) * (Real.exp (-β * r) + Real.sqrt ε) :=
          add_le_add h1 hεp_sqrt_le
      _ = (2 * Real.sqrt (C₂ / (2 * C₁)) / δ ^ 3) * (Real.exp (-β * r) + Real.sqrt ε) := by ring
  have hC₁_le_C : C₁ ≤ C := by
    have h2C₁_ge : 1 ≤ 2 * C₁ := by
      dsimp [C₁]
      rw [show (2 : ℝ) * (32 / ν ^ 4) = 64 / ν ^ 4 by ring, le_div_iff₀ (pow_pos hν0 4)]
      have hν4 : ν ^ 4 ≤ 1 := pow_le_one₀ hν0.le hν1
      linarith
    have hK₁_ge : 2 * C₁ ≤ K₁ := by
      dsimp [K₁]
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      have hpow : 2 * C₁ ≤ (2 * C₁) ^ 9 := le_self_pow₀ h2C₁_ge (by decide)
      nlinarith
    calc C₁ ≤ 2 * C₁ := by linarith
      _ ≤ K₁ := hK₁_ge
      _ ≤ 2 * K₁ * 1 := by linarith
      _ ≤ 2 * K₁ * Real.sqrt (C₂ / (2 * C₁)) := by gcongr
  have hexp_mono : Real.exp (-β * r) ≤ Real.exp (-(δ * r / (2 * C))) := by
    refine Real.exp_le_exp.2 ?_
    dsimp [β]
    rw [show -(δ / (2 * C₁)) * r = -(δ * r / (2 * C₁)) by ring, neg_le_neg_iff]
    gcongr
  calc ‖bulkConductance H₁ lam - bulkConductance H₂ lam‖
      ≤ (d : ℝ) * (K₁ / δ ^ 9) * (Real.exp (-β * r) + Real.sqrt εp) := hnorm_raw
    _ ≤ (d : ℝ) * (K₁ / δ ^ 9) *
          ((2 * Real.sqrt (C₂ / (2 * C₁)) / δ ^ 3) * (Real.exp (-β * r) + Real.sqrt ε)) := by
        gcongr
    _ = (d : ℝ) * (C / δ ^ 12) * (Real.exp (-β * r) + Real.sqrt ε) := by
        dsimp [C]; field_simp [hδ0.ne']
    _ ≤ (d : ℝ) * (C / δ ^ 12) * (Real.exp (-(δ * r / (2 * C))) + Real.sqrt ε) := by
        gcongr

/-- Sharp local stability of the bulk Hall conductance (`\label{prop:2}`) with explicit
fiber-dimension factor $d$ and constant $C_\nu \ge 1$ depending only on $\nu$: if $H_1, H_2$
satisfy Assumption 4 at $(\lambda, \delta)$ and agree up to $\varepsilon$ on $B_{4r}(\mathbf{n})$,
then $|\sigma(H_1, \lambda) - \sigma(H_2, \lambda)| \le
d \frac{C_\nu}{\delta^{12}} (e^{-\delta r / (2 C_\nu)} + \varepsilon^{1/2})$. -/
theorem exists_const_norm_bulkConductance_sub_le_dim {ν : ℝ} (hν : ν ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ C ≥ (1 : ℝ), ∀ {d : ℕ} {ε r : ℝ}, 0 < ε → 0 < r → ∀ (n : ℤ × ℤ)
      {H₁ H₂ : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ : ℝ},
      Assumption4 ν H₁ lam δ → Assumption4 ν H₂ lam δ →
      (∀ x ∈ l1Ball n (4 * r), ∀ y ∈ l1Ball n (4 * r), ‖opBlock (H₁ - H₂) x y‖ ≤ ε) →
      ‖bulkConductance H₁ lam - bulkConductance H₂ lam‖ ≤
        (d : ℝ) * (C / δ ^ 12) * (Real.exp (-(δ * r / (2 * C))) + Real.sqrt ε) := by
  have hν0 : 0 < ν := hν.1
  have hν1 : ν ≤ 1 := hν.2
  let C₁ : ℝ := 32 / ν ^ 4
  let C₂ : ℝ := 2 ^ 35 / ν ^ 20
  let K₁ : ℝ := 12 * Real.pi * 2 ^ 16 * (2 * C₁) ^ 9
  let C : ℝ := 2 * K₁ * Real.sqrt (C₂ / (2 * C₁))
  have hC₁_ge : 1 ≤ C₁ := by
    dsimp [C₁]
    rw [le_div_iff₀ (pow_pos hν0 4)]
    linarith [pow_le_one₀ (n := 4) hν0.le hν1]
  have hC₂_ge : 1 ≤ C₂ / (2 * C₁) := by
    rw [one_le_div (by positivity)]
    have hν20 : ν ^ 20 ≤ ν ^ 4 := by
      rw [show (20 : ℕ) = 4 + 16 by rfl, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hν0.le 4) (pow_le_one₀ hν0.le hν1)
    dsimp [C₁, C₂]
    rw [show 2 * (32 / ν ^ 4) = 64 / ν ^ 4 by ring,
      div_le_div_iff₀ (pow_pos hν0 4) (pow_pos hν0 20)]
    calc 64 * ν ^ 20 ≤ 64 * ν ^ 4 := by gcongr
      _ ≤ 2 ^ 35 * ν ^ 4 := by gcongr; norm_num
  have hC_ge1 : 1 ≤ C := by
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hpow : 1 ≤ (2 * C₁) ^ 9 := one_le_pow₀ (by linarith)
    have hsqrt : 1 ≤ Real.sqrt (C₂ / (2 * C₁)) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hC₂_ge
    have hK₁_ge : 1 ≤ K₁ := by dsimp [K₁]; nlinarith
    dsimp [C]; nlinarith
  refine ⟨C, hC_ge1, fun {d ε r} hε hr n {H₁ H₂ lam δ} hA4₁ hA4₂ hclose ↦ ?_⟩
  let T := translateOp d n
  let Tstar := adjoint (translateOp d n)
  let H₁' := Tstar * H₁ * T
  let H₂' := Tstar * H₂ * T
  have hclose' : ∀ x ∈ l1Ball 0 (4 * r), ∀ y ∈ l1Ball 0 (4 * r), ‖opBlock (H₁' - H₂') x y‖ ≤ ε := by
    intro x hx y hy
    have heq : H₁' - H₂' = Tstar * (H₁ - H₂) * T := by
      dsimp only [H₁', H₂']; simp only [mul_sub, sub_mul]
    rw [heq, opBlock_conj_translateOp]
    have hx' : x + n ∈ l1Ball n (4 * r) := by
      rw [mem_l1Ball_iff, l1Dist_def, add_sub_cancel_right]
      simpa only [mem_l1Ball_iff, l1Dist_def, sub_zero] using hx
    have hy' : y + n ∈ l1Ball n (4 * r) := by
      rw [mem_l1Ball_iff, l1Dist_def, add_sub_cancel_right]
      simpa only [mem_l1Ball_iff, l1Dist_def, sub_zero] using hy
    exact hclose (x + n) hx' (y + n) hy'
  rw [bulkConductance_conj_translateOp hν hA4₁ n, bulkConductance_conj_translateOp hν hA4₂ n]
  exact norm_bulkConductance_sub_le_zero hν hε hr (assumption4_conj_translateOp n hA4₁)
    (assumption4_conj_translateOp n hA4₂) hclose'

/-- Proposition 2 (`\label{prop:2}`, fixed-fiber-dimension verbatim statement): there exists
$C \ge 1$ (depending on $\nu$ and $d$) such that under Assumption 4 and $\varepsilon$-agreement on
$B_{4r}(\mathbf{n})$, $|\sigma(H_1, \lambda) - \sigma(H_2, \lambda)| \le
\frac{C}{\delta^{12}} (e^{-\delta r / (2 C)} + \varepsilon^{1/2})$. -/
theorem proposition2 {d : ℕ} {ν : ℝ} (hν : ν ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ C ≥ (1 : ℝ), ∀ {ε r : ℝ}, 0 < ε → 0 < r → ∀ (n : ℤ × ℤ)
      {H₁ H₂ : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ : ℝ},
      Assumption4 ν H₁ lam δ → Assumption4 ν H₂ lam δ →
      (∀ x ∈ l1Ball n (4 * r), ∀ y ∈ l1Ball n (4 * r), ‖opBlock (H₁ - H₂) x y‖ ≤ ε) →
      ‖bulkConductance H₁ lam - bulkConductance H₂ lam‖ ≤
        (C / δ ^ 12) * (Real.exp (-(δ * r / (2 * C))) + Real.sqrt ε) := by
  obtain ⟨C, hC1, hbd⟩ := exists_const_norm_bulkConductance_sub_le_dim hν
  let C' : ℝ := max C ((d : ℝ) * C)
  have hC'1 : 1 ≤ C' := hC1.trans (le_max_left _ _)
  refine ⟨C', hC'1, fun {ε r} hε hr n {H₁ H₂ lam δ} hA4₁ hA4₂ hclose ↦ ?_⟩
  have h0 := hbd hε hr n hA4₁ hA4₂ hclose
  have hδ0 : 0 < δ := hA4₁.δ_mem.1
  have hCC' : C ≤ C' := le_max_left _ _
  have hdCC' : (d : ℝ) * C ≤ C' := le_max_right _ _
  have hexp : Real.exp (-(δ * r / (2 * C))) ≤ Real.exp (-(δ * r / (2 * C'))) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_le_neg_iff]
    gcongr
  calc ‖bulkConductance H₁ lam - bulkConductance H₂ lam‖
      ≤ (d : ℝ) * (C / δ ^ 12) * (Real.exp (-(δ * r / (2 * C))) + Real.sqrt ε) := h0
    _ = (((d : ℝ) * C) / δ ^ 12) * (Real.exp (-(δ * r / (2 * C))) + Real.sqrt ε) := by ring
    _ ≤ (C' / δ ^ 12) * (Real.exp (-(δ * r / (2 * C'))) + Real.sqrt ε) := by gcongr

/-! ### 3. Quantitative Edge Spectrum Density (`\label{thm:2}`) -/

private lemma exists_l1Ball_subset_of_le_fillingRadius {S : Set (ℤ × ℤ)} {R : ℝ} (hR : 0 < R)
    (hfr : ENNReal.ofReal R ≤ fillingRadius S) :
    ∃ n : ℤ × ℤ, l1Ball n (R / 2) ⊆ S := by
  have hlt : ENNReal.ofReal (R / 2) < fillingRadius S :=
    (ENNReal.ofReal_lt_ofReal_iff hR).2 (half_lt_self hR) |>.trans_le hfr
  rw [fillingRadius_def] at hlt
  obtain ⟨r₀, hr₀⟩ := lt_iSup_iff.1 hlt
  obtain ⟨⟨n, hn⟩, hnr⟩ := lt_iSup_iff.1 hr₀
  rw [ENNReal.ofReal_eq_coe_nnreal (half_pos hR).le, ENNReal.coe_lt_coe] at hnr
  exact ⟨n, (l1Ball_mono (NNReal.coe_lt_coe.2 hnr).le).trans hn⟩

private lemma le_l1Dist_latticeBoundary_of_l1Ball_subset {S : Set (ℤ × ℤ)} {n : ℤ × ℤ} {r : ℝ}
    (hr : 1 ≤ r) (hsub : l1Ball n (8 * r) ⊆ S) {x z : ℤ × ℤ}
    (hx : x ∈ l1Ball n (4 * r)) (hz : z ∈ latticeBoundary S) :
    2 * r ≤ l1Dist x z := by
  have hzn : 8 * r - 1 < l1Dist z n := by
    by_contra hle
    rw [not_lt] at hle
    have hball : l1Ball z 1 ⊆ S := by
      intro w hw
      refine hsub (mem_l1Ball_iff.2 ?_)
      have htri := l1Dist_triangle w z n
      have hwz : l1Dist w z ≤ 1 := mem_l1Ball_iff.1 hw
      linarith
    have hzS : z ∈ S := hball (self_mem_l1Ball zero_le_one)
    rw [latticeBoundary_def, Set.mem_union] at hz
    rcases hz with ⟨_, hnot⟩ | ⟨hzC, _⟩
    · exact hnot hball
    · exact hzC hzS
  have hxn : l1Dist x n ≤ 4 * r := mem_l1Ball_iff.1 hx
  have htri := l1Dist_triangle z x n
  rw [l1Dist_comm z x] at htri
  linarith

private lemma norm_opBlock_sub_pos_le_of_l1Ball_subset {d : ℕ} {ν r : ℝ} (hν : 0 ≤ ν)
    (hr : 1 ≤ r) {H_pos H_neg H_e : LatticeL2 d →L[ℂ] LatticeL2 d} {Ω : Set (ℤ × ℤ)}
    (hA2 : Assumption2 ν H_pos H_neg H_e Ω) {n : ℤ × ℤ} (hsub : l1Ball n (8 * r) ⊆ Ω)
    {x y : ℤ × ℤ} (hx : x ∈ l1Ball n (4 * r)) (hy : y ∈ l1Ball n (4 * r)) :
    ‖opBlock (H_e - H_pos) x y‖ ≤ ν⁻¹ * Real.exp (-4 * ν * r) := by
  have hxΩ : x ∈ Ω := hsub (l1Ball_mono (by linarith : 4 * r ≤ 8 * r) hx)
  have hyΩ : y ∈ Ω := hsub (l1Ball_mono (by linarith : 4 * r ≤ 8 * r) hy)
  have hxΩc : x ∉ Ωᶜ := fun h ↦ h hxΩ
  have herr_eq : opBlock (H_e - H_pos) x y = opBlock (interfaceError H_pos H_neg H_e Ω) x y := by
    simp only [interfaceError_def, opBlock_sub, mul_assoc (indOp d _), opBlock_indOp_mul,
      opBlock_mul_indOp, Set.indicator_of_mem hxΩ, Set.indicator_of_mem hyΩ,
      Set.indicator_of_notMem hxΩc, Pi.one_apply, one_smul, zero_smul, sub_zero]
  rw [herr_eq]
  refine (hA2.norm_interfaceError_le x y).trans ?_
  have hdist : ∀ z ∈ latticeBoundary Ω, 2 * r ≤ l1Dist x z :=
    fun z hz ↦ le_l1Dist_latticeBoundary_of_l1Ball_subset hr hsub hx hz
  have hexp := expNegTwoMulEdist_le_exp_of_forall_le hν (by linarith : 0 ≤ 2 * r) hdist
  have hexp_eq : Real.exp (-2 * ν * (2 * r)) = Real.exp (-4 * ν * r) := by congr 1; ring
  rw [← hexp_eq]
  exact mul_le_mul_of_nonneg_left hexp (inv_nonneg.2 hν)

private lemma norm_opBlock_sub_neg_le_of_l1Ball_subset {d : ℕ} {ν r : ℝ} (hν : 0 ≤ ν)
    (hr : 1 ≤ r) {H_pos H_neg H_e : LatticeL2 d →L[ℂ] LatticeL2 d} {Ω : Set (ℤ × ℤ)}
    (hA2 : Assumption2 ν H_pos H_neg H_e Ω) {n : ℤ × ℤ} (hsub : l1Ball n (8 * r) ⊆ Ωᶜ)
    {x y : ℤ × ℤ} (hx : x ∈ l1Ball n (4 * r)) (hy : y ∈ l1Ball n (4 * r)) :
    ‖opBlock (H_e - H_neg) x y‖ ≤ ν⁻¹ * Real.exp (-4 * ν * r) := by
  have hxΩc : x ∈ Ωᶜ := hsub (l1Ball_mono (by linarith : 4 * r ≤ 8 * r) hx)
  have hyΩc : y ∈ Ωᶜ := hsub (l1Ball_mono (by linarith : 4 * r ≤ 8 * r) hy)
  have hxΩ : x ∉ Ω := hxΩc
  have herr_eq : opBlock (H_e - H_neg) x y = opBlock (interfaceError H_pos H_neg H_e Ω) x y := by
    simp only [interfaceError_def, opBlock_sub, mul_assoc (indOp d _), opBlock_indOp_mul,
      opBlock_mul_indOp, Set.indicator_of_mem hxΩc, Set.indicator_of_mem hyΩc,
      Set.indicator_of_notMem hxΩ, Pi.one_apply, one_smul, zero_smul, sub_zero]
  rw [herr_eq]
  refine (hA2.norm_interfaceError_le x y).trans ?_
  have hdist : ∀ z ∈ latticeBoundary Ω, 2 * r ≤ l1Dist x z := fun z hz ↦
    le_l1Dist_latticeBoundary_of_l1Ball_subset hr hsub hx (by rwa [latticeBoundary_compl])
  have hexp := expNegTwoMulEdist_le_exp_of_forall_le hν (by linarith : 0 ≤ 2 * r) hdist
  have hexp_eq : Real.exp (-2 * ν * (2 * r)) = Real.exp (-4 * ν * r) := by congr 1; ring
  rw [← hexp_eq]
  exact mul_le_mul_of_nonneg_left hexp (inv_nonneg.2 hν)

private lemma eq_of_int_sub_norm_lt_one {a b : ℂ} (ha : ∃ k : ℤ, a = (k : ℂ))
    (hb : ∃ k : ℤ, b = (k : ℂ)) (hlt : ‖a - b‖ < 1) : a = b := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  have hdiff : ka - kb = 0 := by
    rw [← Int.cast_sub, Complex.norm_intCast] at hlt
    have hlt' : |(ka - kb : ℤ)| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at hlt'
    omega
  congr 1
  omega

private lemma exists_mem_spectrum_union_of_fillingRadius {d : ℕ} {ν : ℝ}
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) {C : ℝ}
    (hprop2 : ∀ {ε r : ℝ}, 0 < ε → 0 < r → ∀ (n : ℤ × ℤ)
      {H₁ H₂ : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ : ℝ},
      Assumption4 ν H₁ lam δ → Assumption4 ν H₂ lam δ →
      (∀ x ∈ l1Ball n (4 * r), ∀ y ∈ l1Ball n (4 * r), ‖opBlock (H₁ - H₂) x y‖ ≤ ε) →
      ‖bulkConductance H₁ lam - bulkConductance H₂ lam‖ ≤
        (C / δ ^ 12) * (Real.exp (-(δ * r / (2 * C))) + Real.sqrt ε))
    {H_pos H_neg H_e : LatticeL2 d →L[ℂ] LatticeL2 d} {G : Set ℝ} {Ω : Set (ℤ × ℤ)}
    (hA1 : Assumption1 ν H_pos H_neg G) (hA2 : Assumption2 ν H_pos H_neg H_e Ω)
    {r δ y : ℝ} (hr : 1 ≤ r) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ G)
    (hfrΩ : ENNReal.ofReal (16 * r) ≤ fillingRadius Ω)
    (hfrΩc : ENNReal.ofReal (16 * r) ≤ fillingRadius Ωᶜ)
    (hlt1 : (C / δ ^ 12) * (Real.exp (-(δ * r / (2 * C))) +
      Real.sqrt (ν⁻¹ * Real.exp (-4 * ν * r))) < 1) :
    ∃ lam ∈ Set.Ioo (y - δ) (y + δ),
      lam ∈ spectrum ℝ H_e ∨ lam ∈ spectrum ℝ H_pos ∨ lam ∈ spectrum ℝ H_neg := by
  by_contra hnone
  push Not at hnone
  have hdisj_e : Disjoint (Set.Ioo (y - δ) (y + δ)) (spectrum ℝ H_e) :=
    Set.disjoint_left.2 fun lam hlam ↦ (hnone lam hlam).1
  have hdisj_p : Disjoint (Set.Ioo (y - δ) (y + δ)) (spectrum ℝ H_pos) :=
    Set.disjoint_left.2 fun lam hlam ↦ (hnone lam hlam).2.1
  have hdisj_n : Disjoint (Set.Ioo (y - δ) (y + δ)) (spectrum ℝ H_neg) :=
    Set.disjoint_left.2 fun lam hlam ↦ (hnone lam hlam).2.2
  have hA4_e : Assumption4 ν H_e y δ := ⟨hA2.isSelfAdjoint_edge, hA2.isShortRange_edge, hδ, hdisj_e⟩
  have hA4_p : Assumption4 ν H_pos y δ := ⟨hA1.isSelfAdjoint_pos, hA1.isShortRange_pos, hδ, hdisj_p⟩
  have hA4_n : Assumption4 ν H_neg y δ := ⟨hA1.isSelfAdjoint_neg, hA1.isShortRange_neg, hδ, hdisj_n⟩
  obtain ⟨n_pos, hn_pos⟩ := exists_l1Ball_subset_of_le_fillingRadius (by linarith) hfrΩ
  obtain ⟨n_neg, hn_neg⟩ := exists_l1Ball_subset_of_le_fillingRadius (by linarith) hfrΩc
  have hn_pos' : l1Ball n_pos (8 * r) ⊆ Ω := by
    simpa only [show 16 * r / 2 = 8 * r by ring] using hn_pos
  have hn_neg' : l1Ball n_neg (8 * r) ⊆ Ωᶜ := by
    simpa only [show 16 * r / 2 = 8 * r by ring] using hn_neg
  let ε : ℝ := ν⁻¹ * Real.exp (-4 * ν * r)
  have hε0 : 0 < ε := mul_pos (inv_pos.2 hν.1) (Real.exp_pos _)
  have hr0 : 0 < r := by linarith
  have hdiff_p := hprop2 hε0 hr0 n_pos hA4_e hA4_p fun x hx y' hy' ↦
    norm_opBlock_sub_pos_le_of_l1Ball_subset hν.1.le hr hA2 hn_pos' hx hy'
  have hdiff_n := hprop2 hε0 hr0 n_neg hA4_e hA4_n fun x hx y' hy' ↦
    norm_opBlock_sub_neg_le_of_l1Ball_subset hν.1.le hr hA2 hn_neg' hx hy'
  have heq_p := eq_of_int_sub_norm_lt_one
    (exists_int_bulkConductance_of_assumption4 hν hA4_e)
    (exists_int_bulkConductance_of_assumption4 hν hA4_p) (hdiff_p.trans_lt hlt1)
  have heq_n := eq_of_int_sub_norm_lt_one
    (exists_int_bulkConductance_of_assumption4 hν hA4_e)
    (exists_int_bulkConductance_of_assumption4 hν hA4_n) (hdiff_n.trans_lt hlt1)
  exact hA1.bulkConductance_ne y hy (heq_p.symm.trans heq_n)

private lemma exists_interval_points_of_volume_le {G : Set ℝ}
    {δ lamStar : ℝ} (hδ : 0 < δ) (hlam : lamStar ∈ G) (hvol : ENNReal.ofReal (3 * δ) ≤ volume G) :
    ∃ a' ∈ G, ∃ b' ∈ G, a' ≤ lamStar ∧ lamStar ≤ b' ∧ (5 / 2 : ℝ) * δ ≤ b' - a' := by
  have hpair : ∃ a ∈ G, ∃ b ∈ G, (5 / 2 : ℝ) * δ ≤ b - a := by
    by_contra hnot
    push Not at hnot
    have hbdd_below : BddBelow G :=
      ⟨lamStar - (5 / 2 : ℝ) * δ, fun x hx ↦ by linarith [hnot x hx lamStar hlam]⟩
    have hbdd_above : BddAbove G :=
      ⟨lamStar + (5 / 2 : ℝ) * δ, fun x hx ↦ by linarith [hnot lamStar hlam x hx]⟩
    have hG_ne : G.Nonempty := ⟨lamStar, hlam⟩
    let a₀ := sInf G
    let b₀ := sSup G
    have hsub : G ⊆ Set.Icc a₀ b₀ := fun x hx ↦ ⟨csInf_le hbdd_below hx, le_csSup hbdd_above hx⟩
    have hlen : b₀ - a₀ ≤ (5 / 2 : ℝ) * δ := by
      by_contra hgt
      rw [not_le] at hgt
      let η := (b₀ - a₀ - (5 / 2 : ℝ) * δ) / 2
      have hη : 0 < η := by dsimp [η]; linarith
      obtain ⟨a, haG, ha_lt⟩ := exists_lt_of_csInf_lt hG_ne (lt_add_of_pos_right a₀ hη)
      obtain ⟨b, hbG, hb_gt⟩ := exists_lt_of_lt_csSup hG_ne (sub_lt_self b₀ hη)
      have hba : (5 / 2 : ℝ) * δ < b - a := by dsimp [η] at ha_lt hb_gt; linarith
      exact (hnot a haG b hbG).not_gt hba
    have hvol_lt : volume G < ENNReal.ofReal (3 * δ) := by
      calc volume G ≤ volume (Set.Icc a₀ b₀) := measure_mono hsub
        _ = ENNReal.ofReal (b₀ - a₀) := Real.volume_Icc
        _ < ENNReal.ofReal (3 * δ) :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 3 * δ)).2 (by linarith)
    exact hvol.not_gt hvol_lt
  obtain ⟨a, haG, b, hbG, hba⟩ := hpair
  refine ⟨min a lamStar, ?_, max b lamStar, ?_, min_le_right _ _, le_max_right _ _, ?_⟩
  · rcases min_choice a lamStar with h | h <;> rwa [h]
  · rcases max_choice b lamStar with h | h <;> rwa [h]
  · have h1 : min a lamStar ≤ a := min_le_left _ _
    have h2 : b ≤ max b lamStar := le_max_left _ _
    linarith

private lemma log_le_two_mul_sqrt {R : ℝ} (hR : 0 < R) : Real.log R ≤ 2 * Real.sqrt R := by
  have hs_pos : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hlog_eq : Real.log R = 2 * Real.log (Real.sqrt R) := by
    rw [Real.log_sqrt hR.le]; ring
  have hlog_le : Real.log (Real.sqrt R) ≤ Real.sqrt R - 1 := Real.log_le_sub_one_of_pos hs_pos
  linarith

private lemma exp_neg_twentyFive_halves_log {R : ℝ} (hR : 0 < R) :
    Real.exp (-(25 / 2 : ℝ) * Real.log R) = (R ^ 12 * Real.sqrt R)⁻¹ := by
  have hs_pos : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hlog_eq : Real.log R = 2 * Real.log (Real.sqrt R) := by
    rw [Real.log_sqrt hR.le]; ring
  rw [show -(25 / 2 : ℝ) * Real.log R = -(((12 : ℕ) : ℝ) * Real.log R + Real.log (Real.sqrt R)) by
      rw [hlog_eq]; push_cast; ring,
    Real.exp_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log hR, Real.exp_log hs_pos]

/-- Quantitative density of the edge spectrum (`\label{thm:2}`): for fixed ambient fiber dimension
$d$, there exist $\alpha > 0$ and $R_0 > 0$ (depending on $\nu$ and $d$) such that whenever
$H_\pm, H_e$ satisfy Assumptions 1 and 2 and
$\mathrm{Fr}(\Omega), \mathrm{Fr}(\Omega^c) \ge R \ge R_0$, the set $\Sigma(H_e) \cap \mathcal{G}$
is $\alpha \frac{\ln R}{R}$-dense within $\mathcal{G}$. -/
theorem theorem2 {d : ℕ} {ν : ℝ} (hν : ν ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ α > (0 : ℝ), ∃ R₀ > (0 : ℝ),
      ∀ {H_pos H_neg H_e : LatticeL2 d →L[ℂ] LatticeL2 d} {G : Set ℝ} {Ω : Set (ℤ × ℤ)},
        Assumption1 ν H_pos H_neg G → Assumption2 ν H_pos H_neg H_e Ω →
        ∀ R ≥ R₀, ENNReal.ofReal R ≤ fillingRadius Ω → ENNReal.ofReal R ≤ fillingRadius Ωᶜ →
          IsDeltaDenseIn (spectrum ℝ H_e ∩ G) G (α * Real.log R / R) := by
  obtain ⟨C, hC1, hprop2⟩ := proposition2 (d := d) hν
  let α : ℝ := 1200 * C
  let K_tail : ℝ := Real.sqrt ν⁻¹ * (Nat.factorial 13 : ℝ) * (8 / ν) ^ 13
  let R₀ : ℝ := max 16 (max ((800 * C) ^ 2 + 1) (2 * K_tail + 1))
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hR₀0 : 0 < R₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨α, hα0, R₀, hR₀0, fun {H_pos H_neg H_e G Ω} hA1 hA2 R hR hfrΩ hfrΩc ↦ ?_⟩
  have hR16 : 16 ≤ R := (le_max_left _ _).trans hR
  have hRpos : 0 < R := by linarith
  have hR_sqrt_bd : (800 * C) ^ 2 < R :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans ((le_max_right _ _).trans hR))
  have hR_tail_bd : 2 * K_tail < R :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
  have hlog1 : 1 < Real.log R := by
    rw [← Real.exp_lt_exp, Real.exp_log hRpos]
    exact Real.exp_one_lt_d9.trans_le (by linarith)
  let δ : ℝ := α * Real.log R / (3 * R)
  have hδ_eq : δ = 400 * C * Real.log R / R := by dsimp [δ, α]; ring
  have h3δ_eq : 3 * δ = α * Real.log R / R := by dsimp [δ]; ring
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hδ_lt1 : δ < 1 := by
    have hsqrt_gt : 800 * C < Real.sqrt R := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 800 * C)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hR_sqrt_bd
    have hlog_le := log_le_two_mul_sqrt hRpos
    have hdiv_lt : 800 * C / Real.sqrt R < 1 := (div_lt_one (Real.sqrt_pos.2 hRpos)).2 hsqrt_gt
    calc δ = 400 * C * Real.log R / R := hδ_eq
      _ ≤ 400 * C * (2 * Real.sqrt R) / R := by gcongr
      _ = 800 * C / Real.sqrt R := by
          have hs0 : Real.sqrt R ≠ 0 := (Real.sqrt_pos.2 hRpos).ne'
          field_simp; rw [Real.sq_sqrt hRpos.le]; ring
      _ < 1 := hdiv_lt
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ_pos, hδ_lt1⟩
  let r : ℝ := R / 16
  have hr1 : 1 ≤ r := by dsimp [r]; linarith
  have hC_div_den : C / (400 * C * Real.log R) ^ 12 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : C ≤ 400 * C * Real.log R := by nlinarith
    exact h1.trans (le_self_pow₀ (by nlinarith) (by decide))
  have hterm1 : (C / δ ^ 12) * Real.exp (-(δ * r / (2 * C))) < 1 / 2 := by
    have hexp_eq : δ * r / (2 * C) = (25 / 2 : ℝ) * Real.log R := by
      rw [hδ_eq]; dsimp [r]; field_simp [(zero_lt_one.trans_le hC1).ne']; ring
    rw [hexp_eq, ← neg_mul, exp_neg_twentyFive_halves_log hRpos, hδ_eq, div_pow,
      div_div_eq_mul_div, mul_inv]
    have hcancel : C * R ^ 12 / (400 * C * Real.log R) ^ 12 * ((R ^ 12)⁻¹ * (Real.sqrt R)⁻¹) =
        (C / (400 * C * Real.log R) ^ 12) * (Real.sqrt R)⁻¹ := by
      have hR12 : R ^ 12 ≠ 0 := pow_ne_zero 12 hRpos.ne'
      field_simp [hR12]
    rw [hcancel]
    have hsqrt_ge4 : 4 ≤ Real.sqrt R := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hinv_le : (Real.sqrt R)⁻¹ ≤ 1 / 4 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hsqrt_ge4
    calc (C / (400 * C * Real.log R) ^ 12) * (Real.sqrt R)⁻¹
        ≤ 1 * (1 / 4) := mul_le_mul hC_div_den hinv_le (by positivity) zero_le_one
      _ < 1 / 2 := by norm_num
  have hterm2 : (C / δ ^ 12) * Real.sqrt (ν⁻¹ * Real.exp (-4 * ν * r)) < 1 / 2 := by
    have hCδ_le : C / δ ^ 12 ≤ R ^ 12 := by
      rw [hδ_eq, div_pow, div_div_eq_mul_div]
      calc C * R ^ 12 / (400 * C * Real.log R) ^ 12
          = (C / (400 * C * Real.log R) ^ 12) * R ^ 12 := by ring
        _ ≤ 1 * R ^ 12 := mul_le_mul_of_nonneg_right hC_div_den (by positivity)
        _ = R ^ 12 := one_mul _
    have hsqrt_eq : Real.sqrt (ν⁻¹ * Real.exp (-4 * ν * r)) =
        Real.sqrt ν⁻¹ * Real.exp (-(ν * R / 8)) := by
      rw [Real.sqrt_mul (inv_nonneg.2 hν.1.le)]
      congr 1
      rw [← Real.sqrt_sq (Real.exp_pos (-(ν * R / 8))).le, sq, ← Real.exp_add]
      congr 2; dsimp [r]; ring
    have hx0 : 0 < ν * R / 8 := by have := hν.1; positivity
    have hpow_le : (ν * R / 8) ^ 13 / (Nat.factorial 13 : ℝ) ≤ Real.exp (ν * R / 8) := by
      have hsum := Real.sum_le_exp_of_nonneg hx0.le 14
      have hmem : 13 ∈ Finset.range 14 := Finset.mem_range.2 (by decide)
      exact (Finset.single_le_sum (fun k _ ↦ by positivity) hmem).trans hsum
    have hexp_inv : Real.exp (-(ν * R / 8)) ≤
        ((Nat.factorial 13 : ℝ) * (8 / ν) ^ 13) / R ^ 13 := by
      rw [Real.exp_neg]
      have h1 := inv_anti₀ (by positivity : 0 < (ν * R / 8) ^ 13 / (Nat.factorial 13 : ℝ)) hpow_le
      refine h1.trans_eq ?_
      have hν0 : ν ≠ 0 := hν.1.ne'
      field_simp [hν0, hRpos.ne']
    calc (C / δ ^ 12) * Real.sqrt (ν⁻¹ * Real.exp (-4 * ν * r))
        ≤ R ^ 12 * (Real.sqrt ν⁻¹ * Real.exp (-(ν * R / 8))) := by
          rw [hsqrt_eq]; exact mul_le_mul_of_nonneg_right hCδ_le (by positivity)
      _ ≤ R ^ 12 * (Real.sqrt ν⁻¹ * (((Nat.factorial 13 : ℝ) * (8 / ν) ^ 13) / R ^ 13)) := by
          gcongr
      _ = K_tail / R := by
          dsimp [K_tail]
          rw [show (13 : ℕ) = 12 + 1 by rfl, pow_succ R 12]
          have hR12 : R ^ 12 ≠ 0 := pow_ne_zero 12 hRpos.ne'
          field_simp [hR12, hRpos.ne']
      _ < 1 / 2 := by
          rw [div_lt_div_iff₀ hRpos (by norm_num)]
          linarith
  have hlt1 : (C / δ ^ 12) * (Real.exp (-(δ * r / (2 * C))) +
      Real.sqrt (ν⁻¹ * Real.exp (-4 * ν * r))) < 1 := by
    rw [mul_add]; linarith
  have hfrΩ' : ENNReal.ofReal (16 * r) ≤ fillingRadius Ω := by
    simpa only [show 16 * r = R by dsimp [r]; ring] using hfrΩ
  have hfrΩc' : ENNReal.ofReal (16 * r) ≤ fillingRadius Ωᶜ := by
    simpa only [show 16 * r = R by dsimp [r]; ring] using hfrΩc
  rw [isDeltaDenseIn_iff, ← h3δ_eq]
  rcases lt_or_ge (volume G) (ENNReal.ofReal (3 * δ)) with hvol_lt | hvol_ge
  · exact Or.inl hvol_lt
  · refine Or.inr fun lamStar hlamStar ↦ ?_
    have hgap_pos := isSpectralGap_iff.1 hA1.isSpectralGap_pos
    have hgap_neg := isSpectralGap_iff.1 hA1.isSpectralGap_neg
    obtain ⟨a', ha', b', hb', ha_le, hb_le, hlen⟩ :=
      exists_interval_points_of_volume_le hδ_pos hlamStar hvol_ge
    let y : ℝ := min (max lamStar (a' + (5 / 4 : ℝ) * δ)) (b' - (5 / 4 : ℝ) * δ)
    have hy_lower : a' + (5 / 4 : ℝ) * δ ≤ y :=
      le_min (le_max_right _ _) (by linarith)
    have hy_upper : y ≤ b' - (5 / 4 : ℝ) * δ := min_le_right _ _
    have hy_mem : y ∈ G := hgap_pos.2.1.out ha' hb' ⟨by linarith, by linarith⟩
    have hy_dist : |y - lamStar| ≤ (5 / 4 : ℝ) * δ := by
      rw [abs_le]
      constructor
      · have h1 : lamStar - (5 / 4 : ℝ) * δ ≤ max lamStar (a' + (5 / 4 : ℝ) * δ) :=
          (sub_le_self _ (by linarith)).trans (le_max_left _ _)
        have h2 : lamStar - (5 / 4 : ℝ) * δ ≤ b' - (5 / 4 : ℝ) * δ := by linarith
        linarith [le_min h1 h2]
      · have h1 : max lamStar (a' + (5 / 4 : ℝ) * δ) ≤ lamStar + (5 / 4 : ℝ) * δ :=
          max_le (le_add_of_nonneg_right (by linarith)) (by linarith)
        linarith [min_le_left (max lamStar (a' + (5 / 4 : ℝ) * δ)) (b' - (5 / 4 : ℝ) * δ)]
    obtain ⟨lam, hlam_Ioo, hlam_spec⟩ := exists_mem_spectrum_union_of_fillingRadius hν
      hprop2 hA1 hA2 hr1 hδ_mem hy_mem hfrΩ' hfrΩc' hlt1
    have hlam_G : lam ∈ G := hgap_pos.2.1.out ha' hb'
      ⟨by linarith [hlam_Ioo.1], by linarith [hlam_Ioo.2]⟩
    have hlam_e : lam ∈ spectrum ℝ H_e := by
      rcases hlam_spec with he | hp | hn
      · exact he
      · exact False.elim (Set.disjoint_left.1 hgap_pos.2.2 hlam_G hp)
      · exact False.elim (Set.disjoint_left.1 hgap_neg.2.2 hlam_G hn)
    refine ⟨lam, ⟨hlam_e, hlam_G⟩, ?_⟩
    have hlam_y : |y - lam| < δ := by
      rw [abs_lt]; constructor <;> linarith [hlam_Ioo.1, hlam_Ioo.2]
    calc |lamStar - lam| = |(lamStar - y) + (y - lam)| := by ring_nf
      _ ≤ |lamStar - y| + |y - lam| := abs_add_le _ _
      _ = |y - lamStar| + |y - lam| := by rw [abs_sub_comm]
      _ ≤ (5 / 4 : ℝ) * δ + δ := add_le_add hy_dist hlam_y.le
      _ ≤ 3 * δ := by linarith

/-! ### 4. Emergence of Edge Spectrum (`\label{thm:1}`) -/

/-- Theorem 1 for positive-measure spectral gaps (`main2.tex:219`): deduced directly from Theorem 2
and closedness of $\Sigma(H_e)$ whenever $0 < |\mathcal{G}|$. -/
theorem theorem1_of_volume_pos {d : ℕ} {ν : ℝ} (hν : ν ∈ Set.Ioc (0 : ℝ) 1)
    {H_pos H_neg H_e : LatticeL2 d →L[ℂ] LatticeL2 d} {G : Set ℝ} {Ω : Set (ℤ × ℤ)}
    (hA1 : Assumption1 ν H_pos H_neg G) (hA2 : Assumption2 ν H_pos H_neg H_e Ω)
    (hΩ : fillingRadius Ω = ⊤) (hΩc : fillingRadius Ωᶜ = ⊤) (hvol : 0 < volume G) :
    G ⊆ spectrum ℝ H_e := by
  obtain ⟨α, hα0, R₀, hR₀0, hthm2⟩ := theorem2 (d := d) hν
  intro lamStar hlamStar
  have hcl : IsClosed (spectrum ℝ H_e) := spectrum.isClosed H_e
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u, hu0, hu_lt⟩ : ∃ u : ℝ, 0 < u ∧ ENNReal.ofReal u < volume G := by
    rcases eq_or_ne (volume G) ⊤ with htop | hfin
    · exact ⟨1, zero_lt_one, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · have hpos := ENNReal.toReal_pos hvol.ne' hfin
      refine ⟨(volume G).toReal / 2, half_pos hpos, ?_⟩
      calc ENNReal.ofReal ((volume G).toReal / 2)
          < ENNReal.ofReal (volume G).toReal :=
            (ENNReal.ofReal_lt_ofReal_iff hpos).2 (half_lt_self hpos)
        _ = volume G := ENNReal.ofReal_toReal hfin
  let R : ℝ := max R₀ (max ((2 * α / ε) ^ 2 + 1) ((2 * α / u) ^ 2 + 1))
  have hR_ge : R₀ ≤ R := le_max_left _ _
  have hR_pos : 0 < R := hR₀0.trans_le hR_ge
  have hR_ε : (2 * α / ε) ^ 2 < R :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right _ _))
  have hR_u : (2 * α / u) ^ 2 < R :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))
  have hlog_le : Real.log R ≤ 2 * Real.sqrt R := log_le_two_mul_sqrt hR_pos
  have hs_pos : 0 < Real.sqrt R := Real.sqrt_pos.2 hR_pos
  have hbd_ε : α * Real.log R / R < ε := by
    have hgt : 2 * α / ε < Real.sqrt R := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * α / ε)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hR_ε
    have hmul : 2 * α / Real.sqrt R < ε := by
      rw [div_lt_iff₀ hε] at hgt
      rw [div_lt_iff₀ hs_pos]
      linarith
    calc α * Real.log R / R ≤ α * (2 * Real.sqrt R) / R := by gcongr
      _ = 2 * α / Real.sqrt R := by
          have hs0 : Real.sqrt R ≠ 0 := hs_pos.ne'
          field_simp; rw [Real.sq_sqrt hR_pos.le]
      _ < ε := hmul
  have hbd_u : α * Real.log R / R < u := by
    have hgt : 2 * α / u < Real.sqrt R := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * α / u)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hR_u
    have hmul : 2 * α / Real.sqrt R < u := by
      rw [div_lt_iff₀ hu0] at hgt
      rw [div_lt_iff₀ hs_pos]
      linarith
    calc α * Real.log R / R ≤ α * (2 * Real.sqrt R) / R := by gcongr
      _ = 2 * α / Real.sqrt R := by
          have hs0 : Real.sqrt R ≠ 0 := hs_pos.ne'
          field_simp; rw [Real.sq_sqrt hR_pos.le]
      _ < u := hmul
  have hfrΩ : ENNReal.ofReal R ≤ fillingRadius Ω := by rw [hΩ]; exact le_top
  have hfrΩc : ENNReal.ofReal R ≤ fillingRadius Ωᶜ := by rw [hΩc]; exact le_top
  have hdense := hthm2 hA1 hA2 R hR_ge hfrΩ hfrΩc
  rw [isDeltaDenseIn_iff] at hdense
  rcases hdense with hvol_lt | hpt
  · exfalso
    have hle : ENNReal.ofReal (α * Real.log R / R) ≤ ENNReal.ofReal u :=
      ENNReal.ofReal_le_ofReal hbd_u.le
    exact (hvol_lt.trans_le hle).not_gt hu_lt
  · obtain ⟨lam, ⟨hlam_e, _⟩, hdist⟩ := hpt lamStar hlamStar
    refine ⟨lam, hlam_e, ?_⟩
    rw [Real.dist_eq]
    exact hdist.trans_lt hbd_ε

/-- Theorem 1 (`\label{thm:1}`): if $H_\pm, H_e$ satisfy Assumptions 1 and 2 and
$\mathrm{Fr}(\Omega) = \mathrm{Fr}(\Omega^c) = \infty$, then $\mathcal{G} \subseteq \Sigma(H_e)$,
for every spectral gap $\mathcal{G}$ (including positive-measure intervals and degenerate singleton
gaps). -/
theorem theorem1 {d : ℕ} {ν : ℝ} (hν : ν ∈ Set.Ioc (0 : ℝ) 1)
    {H_pos H_neg H_e : LatticeL2 d →L[ℂ] LatticeL2 d} {G : Set ℝ} {Ω : Set (ℤ × ℤ)}
    (hA1 : Assumption1 ν H_pos H_neg G) (hA2 : Assumption2 ν H_pos H_neg H_e Ω)
    (hΩ : fillingRadius Ω = ⊤) (hΩc : fillingRadius Ωᶜ = ⊤) :
    G ⊆ spectrum ℝ H_e := by
  rcases eq_or_ne (volume G) 0 with _ | hvol_ne
  · intro lamStar hlamStar
    by_contra hnot_e
    have hnot_p : lamStar ∉ spectrum ℝ H_pos :=
      Set.disjoint_left.1 (isSpectralGap_iff.1 hA1.isSpectralGap_pos).2.2 hlamStar
    have hnot_n : lamStar ∉ spectrum ℝ H_neg :=
      Set.disjoint_left.1 (isSpectralGap_iff.1 hA1.isSpectralGap_neg).2.2 hlamStar
    have hopen : IsOpen ((spectrum ℝ H_e)ᶜ ∩ (spectrum ℝ H_pos)ᶜ ∩ (spectrum ℝ H_neg)ᶜ) :=
      ((spectrum.isClosed (𝕜 := ℝ) H_e).isOpen_compl.inter
        (spectrum.isClosed (𝕜 := ℝ) H_pos).isOpen_compl).inter
        (spectrum.isClosed (𝕜 := ℝ) H_neg).isOpen_compl
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen lamStar ⟨⟨hnot_e, hnot_p⟩, hnot_n⟩
    let δ : ℝ := min (η / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hη) (by norm_num)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ0, hδ1⟩
    obtain ⟨C, hC1, hprop2⟩ := proposition2 (d := d) hν
    have ht1 : Tendsto (fun r : ℝ ↦ (C / δ ^ 12) * Real.exp (-(δ * r / (2 * C)))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-(δ / (2 * C)) * r)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
          (neg_lt_zero.2 (div_pos hδ0 (by linarith))))
      simpa only [show ∀ r : ℝ, -(δ * r / (2 * C)) = -(δ / (2 * C)) * r by intro r; ring,
        mul_zero] using hexp.const_mul (C / δ ^ 12)
    have ht2 : Tendsto (fun r : ℝ ↦ (C / δ ^ 12) * Real.sqrt (ν⁻¹ * Real.exp (-4 * ν * r)))
        atTop (𝓝 0) := by
      have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-2 * ν * r)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [hν.1]))
      have hconv : (fun r : ℝ ↦ (C / δ ^ 12) * Real.sqrt (ν⁻¹ * Real.exp (-4 * ν * r))) =
          fun r : ℝ ↦ (C / δ ^ 12 * Real.sqrt ν⁻¹) * Real.exp (-2 * ν * r) := by
        ext r
        rw [Real.sqrt_mul (inv_nonneg.2 hν.1.le), ← mul_assoc]
        congr 1
        rw [← Real.sqrt_sq (Real.exp_pos (-2 * ν * r)).le, sq, ← Real.exp_add]
        congr 2; ring
      rw [hconv]
      simpa only [mul_zero] using hexp.const_mul (C / δ ^ 12 * Real.sqrt ν⁻¹)
    have hsum_t : Tendsto (fun r : ℝ ↦ (C / δ ^ 12) * (Real.exp (-(δ * r / (2 * C))) +
        Real.sqrt (ν⁻¹ * Real.exp (-4 * ν * r)))) atTop (𝓝 0) := by
      simpa only [mul_add, add_zero] using ht1.add ht2
    obtain ⟨r₀, hr₀⟩ := ((hsum_t.eventually (gt_mem_nhds zero_lt_one)).and
      (eventually_ge_atTop (1 : ℝ))).exists
    have hfrΩ : ENNReal.ofReal (16 * r₀) ≤ fillingRadius Ω := by rw [hΩ]; exact le_top
    have hfrΩc : ENNReal.ofReal (16 * r₀) ≤ fillingRadius Ωᶜ := by rw [hΩc]; exact le_top
    obtain ⟨lam, hlam_Ioo, hlam_spec⟩ := exists_mem_spectrum_union_of_fillingRadius hν
      hprop2 hA1 hA2 hr₀.2 hδ_mem hlamStar hfrΩ hfrΩc hr₀.1
    have hlam_ball : lam ∈ Metric.ball lamStar η := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hδη : δ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
      constructor <;> linarith [hlam_Ioo.1, hlam_Ioo.2]
    have hmem := hball hlam_ball
    rcases hlam_spec with he | hp | hn
    · exact hmem.1.1 he
    · exact hmem.1.2 hp
    · exact hmem.2 hn
  · exact theorem1_of_volume_pos hν hA1 hA2 hΩ hΩc (pos_iff_ne_zero.2 hvol_ne)

end Papers.arxiv_2311_00918
