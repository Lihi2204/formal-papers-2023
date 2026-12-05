module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.PlanRounding
public import TauCeti.Data.Matrix.EntropicTransport
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
public import Papers.arxiv_2305_19727.KullbackLeibler
public import Papers.arxiv_2305_19727.LowRankFactorization

/-!
# Balanced OT, Unbalanced OT, and ULOT Reparameterization

This module formalizes Kantorovich OT, balanced low-rank OT,
unbalanced OT, and the unbalanced low-rank OT (`\label{eq-ulot}` and
`\label{eq-ulot-reformulated}`) reparameterization equivalence from Sections 2 and 3.1 of
*Unbalanced Low-rank Optimal Transport Solvers* (`arXiv:2305.19727v1`).

## Source correspondence

- `sections/background.tex`:
  - Kantorovich OT `\label{eq-ot}` (lines 9–13): `mem_transportPolytope_iff`,
    `transportMatrixOfMem`, `unregularizedTransportValue_eq_iInf_transportMatrix_cost`,
    `ofReal_unregularizedTransportValue_eq_transportCost`, `bddBelow_unregularizedTransportValue`,
    `unregularizedTransportValue_le_lowRankOT`.
  - Low-rank OT `\label{eq-lot}` (lines 15–28): `lowRankBalancedSet`,
    `lowRankBalancedSet_eq_transportPolytope_inter_nonnegRank`, `lowRankOT`.
  - Unbalanced OT `\label{eq-uot}` (lines 30–34): `uotObj`, `unbalancedOT`.
- `sections/contrib.tex`:
  - ULOT `\label{eq-ulot}` and factored ULOT `\label{eq-ulot-reformulated}` (lines 10–28):
    `linearFactoredCost`, `ulotFactoredObj`, `ulotPrimal`, `ulotReformulated`,
    `ulotPrimal_eq_ulotReformulated`.

## Formalization Notes

- In `sections/background.tex` (line 27), the RHS prints `R ∈ Π_{a, g}` and
  `⟨C, Q diag(g) R⟩` instead of `R ∈ Π_{b, g}` and `⟨C, Q diag(1 / g) Rᵀ⟩` from line 22
  (`exists_counterexample_eq_lot_printed`).
-/

public section

noncomputable section

open Set MeasureTheory
open scoped BigOperators Matrix ENNReal InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2305_19727

/-! ### 1. Balanced OT, Low-Rank OT, Unbalanced OT, and `TauCeti` Bridges -/

section BalancedTransport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Characterization of membership in `Matrix.transportPolytope a b` via entrywise
nonnegativity and `Matrix.rowSum` / `Matrix.colSum`. -/
theorem mem_transportPolytope_iff {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} :
    P ∈ Matrix.transportPolytope a b ↔ IsNonnegMat P ∧ P.rowSum = a ∧ P.colSum = b := by
  rw [Matrix.mem_transportPolytope, hasMarginals_iff_rowSum_colSum, isNonnegMat_iff]

/-- Every coupling `P ∈ Π_{a, b}` has total mass `|P| = |a| = |b|`. -/
theorem matMass_eq_of_mem_transportPolytope {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope a b) :
    matMass P = vecMass a ∧ matMass P = vecMass b := by
  rw [mem_transportPolytope_iff] at hP
  exact ⟨by rw [matMass_eq_vecMass_rowSum, hP.2.1],
    by rw [matMass_eq_vecMass_colSum, hP.2.2]⟩

/-- Canonical `TauCeti.TransportMatrix` induced by `P ∈ Matrix.transportPolytope a b`. -/
def transportMatrixOfMem {a : ι → ℝ} {b : κ → ℝ} (ha0 : IsNonnegVec a) (ha1 : ∑ i, a i = 1)
    (hb0 : IsNonnegVec b) (hb1 : ∑ j, b j = 1) {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope a b) :
    TauCeti.TransportMatrix (toPMF a ha0 ha1) (toPMF b hb0 hb1) where
  matrix := Matrix.of fun i j ↦ ENNReal.ofReal (P i j)
  row_sum i := by
    rw [mem_transportPolytope_iff] at hP
    simp only [Matrix.of_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ isNonnegMat_iff.mp hP.1 i j, toPMF_apply]
    congr 1
    simpa [Matrix.rowSum_apply] using congr_fun hP.2.1 i
  col_sum j := by
    rw [mem_transportPolytope_iff] at hP
    simp only [Matrix.of_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ isNonnegMat_iff.mp hP.1 i j, toPMF_apply]
    congr 1
    simpa [Matrix.colSum_apply] using congr_fun hP.2.2 j

/-- The `TauCeti.TransportMatrix.cost` of `transportMatrixOfMem` equals `⟪C, P⟫_ℝ`. -/
theorem cost_transportMatrixOfMem {a : ι → ℝ} {b : κ → ℝ} (ha0 : IsNonnegVec a)
    (ha1 : ∑ i, a i = 1) (hb0 : IsNonnegVec b) (hb1 : ∑ j, b j = 1)
    (C : Matrix ι κ ℝ) {P : Matrix ι κ ℝ} (hP : P ∈ Matrix.transportPolytope a b) :
    (transportMatrixOfMem ha0 ha1 hb0 hb1 hP).cost (fun q ↦ C q.1 q.2) = ⟪C, P⟫_ℝ := by
  have hP_nn : ∀ i j, 0 ≤ P i j := isNonnegMat_iff.mp (mem_transportPolytope_iff.mp hP).1
  rw [TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type,
    Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [TauCeti.TransportMatrix.toRealFun_apply, transportMatrixOfMem,
    ENNReal.toReal_ofReal (hP_nn i j)]

/-- Every `TauCeti.TransportMatrix` over `toPMF a` and `toPMF b` yields
`P ∈ Matrix.transportPolytope a b` with equal cost. -/
theorem mem_transportPolytope_of_transportMatrix {a : ι → ℝ} {b : κ → ℝ}
    (ha0 : IsNonnegVec a) (ha1 : ∑ i, a i = 1) (hb0 : IsNonnegVec b) (hb1 : ∑ j, b j = 1)
    (A : TauCeti.TransportMatrix (toPMF a ha0 ha1) (toPMF b hb0 hb1)) :
    (Matrix.of fun i j ↦ A.toRealFun (i, j)) ∈ Matrix.transportPolytope a b := by
  rw [mem_transportPolytope_iff]
  refine ⟨isNonnegMat_iff.mpr fun i j ↦ A.toRealFun_nonneg (i, j), ?_, ?_⟩
  · funext i
    simpa [Matrix.rowSum_apply, toReal_toPMF_apply,
      ENNReal.toReal_ofReal (isNonnegVec_iff.mp ha0 i)] using A.sum_toRealFun_row i
  · funext j
    simpa [Matrix.colSum_apply, toReal_toPMF_apply,
      ENNReal.toReal_ofReal (isNonnegVec_iff.mp hb0 j)] using A.sum_toRealFun_col j

/-- Bridge between `C.unregularizedTransportValue a b` and `TauCeti.TransportMatrix.cost`
attainment. -/
theorem unregularizedTransportValue_eq_iInf_transportMatrix_cost
    {a : ι → ℝ} {b : κ → ℝ} (ha0 : IsNonnegVec a) (ha1 : ∑ i, a i = 1)
    (hb0 : IsNonnegVec b) (hb1 : ∑ j, b j = 1) (C : Matrix ι κ ℝ) :
    ∃ A : TauCeti.TransportMatrix (toPMF a ha0 ha1) (toPMF b hb0 hb1),
      C.unregularizedTransportValue a b = A.cost (fun q ↦ C q.1 q.2) ∧
      ∀ B : TauCeti.TransportMatrix (toPMF a ha0 ha1) (toPMF b hb0 hb1),
        A.cost (fun q ↦ C q.1 q.2) ≤ B.cost (fun q ↦ C q.1 q.2) := by
  obtain ⟨A, hA⟩ := TauCeti.TransportMatrix.exists_forall_cost_le (fun q ↦ C q.1 q.2)
    (toPMF a ha0 ha1) (toPMF b hb0 hb1)
  refine ⟨A, ?_, hA⟩
  let P0 : Matrix ι κ ℝ := Matrix.of fun i j ↦ A.toRealFun (i, j)
  have hP0_mem : P0 ∈ Matrix.transportPolytope a b :=
    mem_transportPolytope_of_transportMatrix ha0 ha1 hb0 hb1 A
  have hP0_cost : C.unregularizedTransportCost P0 = A.cost (fun q ↦ C q.1 q.2) :=
    Matrix.unregularizedTransportCost_toRealFun C A
  have hmin : IsMinOn C.unregularizedTransportCost (Matrix.transportPolytope a b) P0 := by
    refine isMinOn_iff.mpr fun P hP ↦ ?_
    rw [hP0_cost, Matrix.unregularizedTransportCost_eq_inner,
      ← cost_transportMatrixOfMem ha0 ha1 hb0 hb1 C hP]
    exact hA (transportMatrixOfMem ha0 ha1 hb0 hb1 hP)
  rw [Matrix.unregularizedTransportValue_eq_of_isMinOn hP0_mem hmin, hP0_cost]

/-- Bridge between `Matrix.unregularizedTransportValue` and `TauCeti.transportCost` on discrete
probability measures for nonnegative cost matrices `C`. -/
theorem ofReal_unregularizedTransportValue_eq_transportCost
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha0 : IsNonnegVec a) (ha1 : ∑ i, a i = 1)
    (hb0 : IsNonnegVec b) (hb1 : ∑ j, b j = 1)
    {C : Matrix ι κ ℝ} (hC : IsNonnegMat C) :
    ENNReal.ofReal (C.unregularizedTransportValue a b) =
      TauCeti.transportCost (fun q : ι × κ ↦ ENNReal.ofReal (C q.1 q.2))
        (toPMF a ha0 ha1).toMeasure (toPMF b hb0 hb1).toMeasure := by
  obtain ⟨A, hk_eq, hA_min⟩ :=
    unregularizedTransportValue_eq_iInf_transportMatrix_cost ha0 ha1 hb0 hb1 C
  have hC_nn : ∀ i j, 0 ≤ C i j := isNonnegMat_iff.mp hC
  have hc_int (B : TauCeti.TransportMatrix (toPMF a ha0 ha1) (toPMF b hb0 hb1)) :
      ∫⁻ z, ENNReal.ofReal (C z.1 z.2) ∂B.toPMF.toMeasure =
        ENNReal.ofReal (B.cost (fun q ↦ C q.1 q.2)) := by
    rw [lintegral_fintype, TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    have hnn : ∀ i j, 0 ≤ C i j * B.toRealFun (i, j) :=
      fun i j ↦ mul_nonneg (hC_nn i j) (B.toRealFun_nonneg (i, j))
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      TauCeti.TransportMatrix.toPMF_apply, TauCeti.TransportMatrix.toRealFun_apply,
      ENNReal.ofReal_mul (hC_nn i j), ENNReal.ofReal_toReal (B.apply_ne_top i j)]
  rw [hk_eq, ← hc_int A]
  refine le_antisymm ?_ (TauCeti.transportCost_le_lintegral A.isCoupling_toPMF_toMeasure _)
  refine TauCeti.le_transportCost fun μ hμ ↦ ?_
  obtain ⟨B, rfl⟩ := hμ.exists_transportMatrix
  rw [hc_int A, hc_int B]
  exact ENNReal.ofReal_le_ofReal (hA_min B)

/-- The set of balanced rank-`r` couplings
`Π_{a, b}(r) = {P | ∃ Q ∈ Π_{a, g}, R ∈ Π_{b, g}, g ∈ Δ_r⁺, P = Q diag(1 / g) Rᵀ}`. -/
def lowRankBalancedSet (a : ι → ℝ) (b : κ → ℝ) (ρ : Type*) [Fintype ρ] : Set (Matrix ι κ ℝ) :=
  {P | ∃ (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ),
    Q ∈ Matrix.transportPolytope a g ∧ R ∈ Matrix.transportPolytope b g ∧
      IsPosSimplexVec g ∧ P = factoredCoupling Q R g}

theorem lowRankBalancedSet_def (a : ι → ℝ) (b : κ → ℝ) (ρ : Type*) [Fintype ρ] :
    lowRankBalancedSet a b ρ =
      {P | ∃ (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ),
        Q ∈ Matrix.transportPolytope a g ∧ R ∈ Matrix.transportPolytope b g ∧
          IsPosSimplexVec g ∧ P = factoredCoupling Q R g} := (rfl)

/-- Balanced low-rank optimal transport `LOT_r(μ, ν) = inf_{P ∈ Π_{a, b}(r)} ⟨C, P⟩`. -/
def lowRankOT (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (ρ : Type*) [Fintype ρ] : ℝ :=
  sInf ((fun P ↦ ⟪C, P⟫_ℝ) '' lowRankBalancedSet a b ρ)

theorem lowRankOT_def (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (ρ : Type*) [Fintype ρ] :
    lowRankOT C a b ρ = sInf ((fun P ↦ ⟪C, P⟫_ℝ) '' lowRankBalancedSet a b ρ) := (rfl)

/-- The unbalanced optimal transport objective
`⟨C, P⟩ + τ₁ KL(P 1_m | a) + τ₂ KL(Pᵀ 1_n | b)`. -/
def uotObj (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) (P : Matrix ι κ ℝ) : ℝ :=
  ⟪C, P⟫_ℝ + τ₁ * klDivVec P.rowSum a + τ₂ * klDivVec P.colSum b

theorem uotObj_def (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) (P : Matrix ι κ ℝ) :
    uotObj C a b τ₁ τ₂ P =
      ⟪C, P⟫_ℝ + τ₁ * klDivVec P.rowSum a + τ₂ * klDivVec P.colSum b := (rfl)

/-- Unbalanced optimal transport value `UOT(μ, ν) = inf_{P ∈ ℝ₊^{n × m}} uotObj(P)`. -/
def unbalancedOT (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) : ℝ :=
  sInf (uotObj C a b τ₁ τ₂ '' {P | IsNonnegMat P})

theorem unbalancedOT_def (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) :
    unbalancedOT C a b τ₁ τ₂ = sInf (uotObj C a b τ₁ τ₂ '' {P | IsNonnegMat P}) := (rfl)

/-- Nonnegativity, `BddBelow`, and nonemptiness guard for `C.unregularizedTransportValue a b`. -/
theorem bddBelow_unregularizedTransportValue {C : Matrix ι κ ℝ} (hC : IsNonnegMat C)
    {a : ι → ℝ} {b : κ → ℝ} (ha : IsNonnegVec a) (hb : IsNonnegVec b)
    (hmass : vecMass a = vecMass b) :
    (∀ P ∈ Matrix.transportPolytope a b, 0 ≤ ⟪C, P⟫_ℝ) ∧
      BddBelow ((fun P ↦ ⟪C, P⟫_ℝ) '' Matrix.transportPolytope a b) ∧
      ((fun P ↦ ⟪C, P⟫_ℝ) '' Matrix.transportPolytope a b).Nonempty ∧
      0 ≤ C.unregularizedTransportValue a b := by
  have hnn : ∀ P ∈ Matrix.transportPolytope a b, 0 ≤ ⟪C, P⟫_ℝ := fun P hP ↦ by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (isNonnegMat_iff.mp hC i j)
        (isNonnegMat_iff.mp (mem_transportPolytope_iff.mp hP).1 i j)
  have hne_tp : (Matrix.transportPolytope a b).Nonempty :=
    Matrix.transportPolytope_nonempty_of_nonneg (isNonnegVec_iff.mp ha) (isNonnegVec_iff.mp hb)
      (by simpa [vecMass_def] using hmass)
  have hne : ((fun P ↦ ⟪C, P⟫_ℝ) '' Matrix.transportPolytope a b).Nonempty := hne_tp.image _
  have hcomp : IsCompact (C.unregularizedTransportCost '' Matrix.transportPolytope a b) :=
    (Matrix.isCompact_transportPolytope a b).image (Matrix.continuous_unregularizedTransportCost C)
  have heq : (fun P ↦ ⟪C, P⟫_ℝ) '' Matrix.transportPolytope a b =
      C.unregularizedTransportCost '' Matrix.transportPolytope a b := by
    ext v
    simp only [Set.mem_image, Matrix.unregularizedTransportCost_eq_inner]
  have hbdd : BddBelow ((fun P ↦ ⟪C, P⟫_ℝ) '' Matrix.transportPolytope a b) := by
    rw [heq]
    exact hcomp.bddBelow
  have hge : 0 ≤ C.unregularizedTransportValue a b := by
    rw [Matrix.unregularizedTransportValue_def]
    refine le_csInf (hne_tp.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [Matrix.unregularizedTransportCost_eq_inner]
    exact hnn P hP
  exact ⟨hnn, hbdd, hne, hge⟩

/-- Nonnegativity, `BddBelow`, and nonemptiness guard for `unbalancedOT C a b τ₁ τ₂`. -/
theorem bddBelow_unbalancedOT {C : Matrix ι κ ℝ} (hC : IsNonnegMat C)
    {a : ι → ℝ} {b : κ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    (∀ P, IsNonnegMat P → 0 ≤ uotObj C a b τ₁ τ₂ P) ∧
      BddBelow (uotObj C a b τ₁ τ₂ '' {P | IsNonnegMat P}) ∧
      (uotObj C a b τ₁ τ₂ '' {P | IsNonnegMat P}).Nonempty ∧
      0 ≤ unbalancedOT C a b τ₁ τ₂ := by
  have hnn : ∀ P, IsNonnegMat P → 0 ≤ uotObj C a b τ₁ τ₂ P := fun P hP ↦ by
    rw [uotObj_def, Matrix.frobenius_real_inner_eq_sum_mul]
    have h1 : 0 ≤ ∑ i, ∑ j, C i j * P i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (isNonnegMat_iff.mp hC i j) (isNonnegMat_iff.mp hP i j)
    have h2 := mul_nonneg hτ₁ (klDivVec_nonneg (isNonnegVec_rowSum hP) ha)
    have h3 := mul_nonneg hτ₂ (klDivVec_nonneg (isNonnegVec_colSum hP) hb)
    linarith
  have hne : (uotObj C a b τ₁ τ₂ '' {P | IsNonnegMat P}).Nonempty :=
    ⟨_, ⟨0, isNonnegMat_iff.mpr fun _ _ ↦ le_rfl, rfl⟩⟩
  exact ⟨hnn, ⟨0, fun _ ⟨P, hP, h⟩ ↦ h ▸ hnn P hP⟩, hne,
    by rw [unbalancedOT_def]; exact le_csInf hne fun _ ⟨P, hP, h⟩ ↦ h ▸ hnn P hP⟩

end BalancedTransport

/-! ### 2. Balanced Low-Rank Couplings and ULOT Reparameterization -/

section LowRankTransport

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- Every balanced factored tuple `(Q, R, g)` with `Q ∈ Π_{a, g}`, `R ∈ Π_{b, g}`, and
`g ≥ 0` belongs to `Π_r` and produces a coupling `Q diag(1 / g) Rᵀ ∈ Π_{a, b}`. -/
theorem factoredCoupling_mem_transportPolytope {a : ι → ℝ} {b : κ → ℝ}
    {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hQ : Q ∈ Matrix.transportPolytope a g) (hR : R ∈ Matrix.transportPolytope b g)
    (hg : IsNonnegVec g) :
    factoredCoupling Q R g ∈ Matrix.transportPolytope a b := by
  rw [mem_transportPolytope_iff] at hQ hR ⊢
  have hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ :=
    mem_lowRankFactorSet_iff.mpr ⟨hQ.1, hR.1, hg, hQ.2.2, hR.2.2⟩
  refine ⟨isNonnegMat_factoredCoupling hQ.1 hR.1 hg, ?_, ?_⟩
  · rw [rowSum_factoredCoupling hζ, hQ.2.1]
  · rw [colSum_factoredCoupling hζ, hR.2.1]

/-- Every balanced low-rank coupling in `Π_{a, b}(r)` lies in the transport polytope `Π_{a, b}`. -/
theorem lowRankBalancedSet_subset_transportPolytope (a : ι → ℝ) (b : κ → ℝ) :
    lowRankBalancedSet a b ρ ⊆ Matrix.transportPolytope a b := by
  rintro P ⟨Q, R, g, hQ, hR, hg, rfl⟩
  exact factoredCoupling_mem_transportPolytope hQ hR hg.isNonnegVec

/-- Nonemptiness of the balanced low-rank coupling set `Π_{a, b}(r)` whenever `ρ` is nonempty and
`a, b ≥ 0` are probability marginals (`∑ a = 1`, `∑ b = 1`). -/
theorem nonempty_lowRankBalancedSet [Nonempty ρ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : IsNonnegVec a) (ha1 : ∑ i, a i = 1) (hb : IsNonnegVec b) (hb1 : ∑ j, b j = 1) :
    (lowRankBalancedSet a b ρ).Nonempty := by
  let r : ℝ := Fintype.card ρ
  have hr : 0 < r := Nat.cast_pos.mpr Fintype.card_pos
  let g : ρ → ℝ := fun _ ↦ 1 / r
  let Q : Matrix ι ρ ℝ := Matrix.of fun i l ↦ a i * g l
  let R : Matrix κ ρ ℝ := Matrix.of fun j l ↦ b j * g l
  have hg_pos : IsPosVec g := isPosVec_iff.mpr fun _ ↦ div_pos zero_lt_one hr
  have hg_sum : ∑ l : ρ, g l = 1 := by
    simp only [g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hr.ne'
  have hg : IsPosSimplexVec g := isPosSimplexVec_iff.mpr ⟨hg_pos, hg_sum⟩
  have hQ : Q ∈ Matrix.transportPolytope a g := mem_transportPolytope_iff.mpr
    ⟨isNonnegMat_iff.mpr fun i l ↦ mul_nonneg (isNonnegVec_iff.mp ha i)
        (isNonnegVec_iff.mp hg.isNonnegVec l),
      funext fun i ↦ by simp only [Matrix.rowSum_apply, Q, Matrix.of_apply, ← Finset.mul_sum,
        hg_sum, mul_one],
      funext fun l ↦ by simp only [Matrix.colSum_apply, Q, Matrix.of_apply, ← Finset.sum_mul,
        ha1, one_mul]⟩
  have hR : R ∈ Matrix.transportPolytope b g := mem_transportPolytope_iff.mpr
    ⟨isNonnegMat_iff.mpr fun j l ↦ mul_nonneg (isNonnegVec_iff.mp hb j)
        (isNonnegVec_iff.mp hg.isNonnegVec l),
      funext fun j ↦ by simp only [Matrix.rowSum_apply, R, Matrix.of_apply, ← Finset.mul_sum,
        hg_sum, mul_one],
      funext fun l ↦ by simp only [Matrix.colSum_apply, R, Matrix.of_apply, ← Finset.sum_mul,
        hb1, one_mul]⟩
  exact ⟨factoredCoupling Q R g, Q, R, g, hQ, hR, hg, rfl⟩

/-- Nonnegativity, `BddBelow`, and nonemptiness guard for `lowRankOT C a b ρ`. -/
theorem bddBelow_lowRankOT {C : Matrix ι κ ℝ} (hC : IsNonnegMat C) [Nonempty ρ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : IsNonnegVec a) (ha1 : ∑ i, a i = 1)
    (hb : IsNonnegVec b) (hb1 : ∑ j, b j = 1) :
    (∀ P ∈ lowRankBalancedSet a b ρ, 0 ≤ ⟪C, P⟫_ℝ) ∧
      BddBelow ((fun P ↦ ⟪C, P⟫_ℝ) '' lowRankBalancedSet a b ρ) ∧
      ((fun P ↦ ⟪C, P⟫_ℝ) '' lowRankBalancedSet a b ρ).Nonempty ∧
      0 ≤ lowRankOT C a b ρ := by
  have hnn : ∀ P ∈ lowRankBalancedSet a b ρ, 0 ≤ ⟪C, P⟫_ℝ := fun P hP ↦ by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (isNonnegMat_iff.mp hC i j)
        (isNonnegMat_iff.mp (mem_transportPolytope_iff.mp
          (lowRankBalancedSet_subset_transportPolytope a b hP)).1 i j)
  have hne : ((fun P ↦ ⟪C, P⟫_ℝ) '' lowRankBalancedSet a b ρ).Nonempty :=
    (nonempty_lowRankBalancedSet ha ha1 hb hb1).image _
  exact ⟨hnn, ⟨0, fun _ ⟨P, hP, h⟩ ↦ h ▸ hnn P hP⟩, hne,
    by rw [lowRankOT_def]; exact le_csInf hne fun _ ⟨P, hP, h⟩ ↦ h ▸ hnn P hP⟩

/-- Monotonicity `C.unregularizedTransportValue a b ≤ lowRankOT C a b ρ`: restricting couplings
to nonnegative rank `≤ |ρ|` cannot decrease the optimal transport cost. -/
theorem unregularizedTransportValue_le_lowRankOT (C : Matrix ι κ ℝ) [Nonempty ρ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : IsNonnegVec a) (ha1 : ∑ i, a i = 1)
    (hb : IsNonnegVec b) (hb1 : ∑ j, b j = 1) :
    C.unregularizedTransportValue a b ≤ lowRankOT C a b ρ := by
  rw [lowRankOT_def]
  refine le_csInf ((nonempty_lowRankBalancedSet ha ha1 hb hb1).image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  dsimp only
  rw [← Matrix.unregularizedTransportCost_eq_inner]
  exact Matrix.unregularizedTransportValue_le_unregularizedTransportCost C
    (lowRankBalancedSet_subset_transportPolytope a b hP)

private lemma sum_redistribute_eq {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} {l₀ : α} (hl₀ : l₀ ∈ S) {K : ℝ} (hK : (S.card : ℝ) = K) (hK0 : K ≠ 0)
    {u : α → ℝ} (hu : ∀ l ∈ S, l ≠ l₀ → u l = 0) :
    (∑ l, if l ∈ S then u l₀ / K else u l) = ∑ l, u l := by
  rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S u]
  have h1 : (∑ l ∈ S, if l ∈ S then u l₀ / K else u l) = u l₀ := by
    calc (∑ l ∈ S, if l ∈ S then u l₀ / K else u l) = ∑ _ ∈ S, u l₀ / K :=
          Finset.sum_congr rfl fun l hl ↦ by simp [hl]
      _ = (S.card : ℝ) * (u l₀ / K) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = u l₀ := by rw [hK, mul_div_cancel₀ _ hK0]
  have h2 : ∑ l ∈ S, u l = u l₀ := by
    rw [← Finset.add_sum_erase S u hl₀]
    have hz : ∑ l ∈ S.erase l₀, u l = 0 := Finset.sum_eq_zero fun l hl ↦
      hu l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl)
    linarith
  have h3 : (∑ l ∈ Sᶜ, if l ∈ S then u l₀ / K else u l) = ∑ l ∈ Sᶜ, u l :=
    Finset.sum_congr rfl fun l hl ↦ by simp [Finset.mem_compl.mp hl]
  linarith

/-- **Equivalence of Balanced Low-Rank Couplings**: when `a` and `b` are unit-mass distributions,
`Π_{a, b}(r)` coincides with `{P ∈ Π_{a, b} | rk₊(P) ≤ r}` (obtained by splitting a strictly
positive latent coordinate to ensure `g > 0`). -/
theorem lowRankBalancedSet_eq_transportPolytope_inter_nonnegRank {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∑ i, a i = 1) :
    lowRankBalancedSet a b ρ = Matrix.transportPolytope a b ∩ {P | HasNonnegRankLe ρ P} := by
  ext P
  constructor
  · rintro ⟨Q, R, g, hQ, hR, hg, rfl⟩
    refine ⟨factoredCoupling_mem_transportPolytope hQ hR hg.isNonnegVec, ?_⟩
    rw [Set.mem_ofPred_eq, hasNonnegRankLe_iff_exists_mem_lowRankFactorSet]
    rw [mem_transportPolytope_iff] at hQ hR
    exact ⟨Q, R, g, mem_lowRankFactorSet_iff.mpr
      ⟨hQ.1, hR.1, hg.isNonnegVec, hQ.2.2, hR.2.2⟩, rfl⟩
  · rintro ⟨hP_tp, hP_rk⟩
    rw [Set.mem_ofPred_eq, hasNonnegRankLe_iff_exists_mem_lowRankFactorSet] at hP_rk
    rcases hP_rk with ⟨Q₀, R₀, g₀, hζ₀, rfl⟩
    rcases mem_lowRankFactorSet_iff.mp hζ₀ with ⟨hQ0_nn, hR0_nn, hg0_nn, hcolQ0, hcolR0⟩
    have hmass : ∑ l, g₀ l = 1 := by
      rw [← vecMass_def, ← matMass_factoredCoupling hζ₀,
        (matMass_eq_of_mem_transportPolytope hP_tp).1, vecMass_def, ha]
    have hex : ∃ l₀ : ρ, 0 < g₀ l₀ := by
      by_contra hnone; push Not at hnone
      have hle : ∑ l, g₀ l ≤ 0 := Finset.sum_nonpos fun l _ ↦ hnone l
      linarith
    rcases hex with ⟨l₀, hl₀⟩
    classical
    let S : Finset ρ := insert l₀ (Finset.univ.filter fun l ↦ g₀ l = 0)
    have hl₀S : l₀ ∈ S := Finset.mem_insert_self l₀ _
    let K : ℝ := (S.card : ℝ)
    have hK_pos : 0 < K := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨l₀, hl₀S⟩)
    let Q : Matrix ι ρ ℝ := Matrix.of fun i l ↦ if l ∈ S then Q₀ i l₀ / K else Q₀ i l
    let R : Matrix κ ρ ℝ := Matrix.of fun j l ↦ if l ∈ S then R₀ j l₀ / K else R₀ j l
    let g : ρ → ℝ := fun l ↦ if l ∈ S then g₀ l₀ / K else g₀ l
    have hg0 : ∀ l ∈ S, l ≠ l₀ → g₀ l = 0 := fun l hl hne ↦ by simpa [S, hne] using hl
    have hQ0_zero : ∀ l ∈ S, l ≠ l₀ → ∀ i, Q₀ i l = 0 := fun l hl hne i ↦
      entry_eq_zero_of_colSum_eq_zero hQ0_nn (by simpa [hg0 l hl hne] using congr_fun hcolQ0 l) i
    have hR0_zero : ∀ l ∈ S, l ≠ l₀ → ∀ j, R₀ j l = 0 := fun l hl hne j ↦
      entry_eq_zero_of_colSum_eq_zero hR0_nn (by simpa [hg0 l hl hne] using congr_fun hcolR0 l) j
    have hg_pos : IsPosVec g := isPosVec_iff.mpr fun l ↦ by
      by_cases hl : l ∈ S
      · simp [g, hl, div_pos hl₀ hK_pos]
      · have hne0 : g₀ l ≠ 0 := fun hz ↦
          hl (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hz⟩))
        simp [g, hl, lt_of_le_of_ne (isNonnegVec_iff.mp hg0_nn l) hne0.symm]
    have hg_sum : ∑ l, g l = 1 := by
      rw [← hmass]
      exact sum_redistribute_eq hl₀S rfl hK_pos.ne' hg0
    have hcolQ : Q.colSum = g := funext fun l ↦ by
      simp only [Matrix.colSum_apply, Q, Matrix.of_apply, g]
      split_ifs
      · rw [← Finset.sum_div, ← Matrix.colSum_apply, congr_fun hcolQ0 l₀]
      · rw [← Matrix.colSum_apply, congr_fun hcolQ0 l]
    have hcolR : R.colSum = g := funext fun l ↦ by
      simp only [Matrix.colSum_apply, R, Matrix.of_apply, g]
      split_ifs
      · rw [← Finset.sum_div, ← Matrix.colSum_apply, congr_fun hcolR0 l₀]
      · rw [← Matrix.colSum_apply, congr_fun hcolR0 l]
    have hrowQ : Q.rowSum = a := by
      rw [mem_transportPolytope_iff] at hP_tp
      rw [← hP_tp.2.1, rowSum_factoredCoupling hζ₀]
      funext i
      rw [Matrix.rowSum_apply, Matrix.rowSum_apply]
      simp only [Q, Matrix.of_apply]
      exact sum_redistribute_eq hl₀S rfl hK_pos.ne' (fun l hl hne ↦ hQ0_zero l hl hne i)
    have hrowR : R.rowSum = b := by
      rw [mem_transportPolytope_iff] at hP_tp
      rw [← hP_tp.2.2, colSum_factoredCoupling hζ₀]
      funext j
      rw [Matrix.rowSum_apply, Matrix.rowSum_apply]
      simp only [R, Matrix.of_apply]
      exact sum_redistribute_eq hl₀S rfl hK_pos.ne' (fun l hl hne ↦ hR0_zero l hl hne j)
    have hQnn : IsNonnegMat Q := isNonnegMat_iff.mpr fun i l ↦ by
      dsimp only [Q, Matrix.of_apply]
      split_ifs
      · exact div_nonneg (isNonnegMat_iff.mp hQ0_nn i l₀) hK_pos.le
      · exact isNonnegMat_iff.mp hQ0_nn i l
    have hRnn : IsNonnegMat R := isNonnegMat_iff.mpr fun j l ↦ by
      dsimp only [R, Matrix.of_apply]
      split_ifs
      · exact div_nonneg (isNonnegMat_iff.mp hR0_nn j l₀) hK_pos.le
      · exact isNonnegMat_iff.mp hR0_nn j l
    refine ⟨Q, R, g, mem_transportPolytope_iff.mpr ⟨hQnn, hrowQ, hcolQ⟩,
      mem_transportPolytope_iff.mpr ⟨hRnn, hrowR, hcolR⟩,
      isPosSimplexVec_iff.mpr ⟨hg_pos, hg_sum⟩, ?_⟩
    ext i j
    simp only [factoredCoupling_apply, Q, R, g, Matrix.of_apply]
    let u : ρ → ℝ := fun l ↦ Q₀ i l * (g₀ l)⁻¹ * R₀ j l
    have hrewrite : ∀ l : ρ,
        (if l ∈ S then Q₀ i l₀ / K else Q₀ i l) * (if l ∈ S then g₀ l₀ / K else g₀ l)⁻¹ *
          (if l ∈ S then R₀ j l₀ / K else R₀ j l) =
        if l ∈ S then u l₀ / K else u l := fun l ↦ by
      by_cases hl : l ∈ S
      · simp only [hl, ↓reduceIte, u]
        have := hK_pos.ne'; have := hl₀.ne'
        field_simp
      · simp [hl, u]
    simp_rw [hrewrite]
    exact (sum_redistribute_eq hl₀S rfl hK_pos.ne' fun l hl hne ↦ by
      simp [hQ0_zero l hl hne i]).symm

/-- Linear factored transport cost `ℒ_C(Q, R, g) = ⟨C, Q diag(1 / g) Rᵀ⟩`. -/
def linearFactoredCost (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : ℝ :=
  ⟪C, factoredCoupling Q R g⟫_ℝ

theorem linearFactoredCost_def (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ)
    (g : ρ → ℝ) :
    linearFactoredCost C Q R g = ⟪C, factoredCoupling Q R g⟫_ℝ := (rfl)

/-- The reformulated ULOT objective `ℒ_C(Q, R, g) + 𝒢_{a, b}(Q, R, g)` on `Π_r`. -/
def ulotFactoredObj (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (ζ : Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ)) : ℝ :=
  linearFactoredCost C ζ.1 ζ.2.1 ζ.2.2 + marginalPenalty τ₁ τ₂ a b ζ.1 ζ.2.1

theorem ulotFactoredObj_def (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (ζ : Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ)) :
    ulotFactoredObj C a b τ₁ τ₂ ζ =
      linearFactoredCost C ζ.1 ζ.2.1 ζ.2.2 + marginalPenalty τ₁ τ₂ a b ζ.1 ζ.2.1 := (rfl)

/-- For `(Q, R, g) ∈ Π_r`, the factored ULOT objective equals the primal UOT objective at
`P = Q diag(1 / g) Rᵀ`. -/
theorem uotObj_factoredCoupling_eq_ulotFactoredObj (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (τ₁ τ₂ : ℝ) {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ) :
    uotObj C a b τ₁ τ₂ (factoredCoupling Q R g) = ulotFactoredObj C a b τ₁ τ₂ (Q, R, g) := by
  simp only [uotObj_def, ulotFactoredObj_def, linearFactoredCost_def, marginalPenalty_def,
    klPenalty_def, rowSum_factoredCoupling hζ, colSum_factoredCoupling hζ, add_assoc]

/-- **Equivalence of Primal and Factored Unbalanced Low-Rank Optimal Transport**:
The set of objective values achieved over `{P | rk₊(P) ≤ r}` coincides identically with the set of
objective values achieved over `Π_r`. -/
theorem image_uotObj_hasNonnegRankLe_eq_image_ulotFactoredObj
    (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) :
    uotObj C a b τ₁ τ₂ '' {P | HasNonnegRankLe ρ P} =
      ulotFactoredObj C a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ := by
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨P, hP, rfl⟩
    rcases (hasNonnegRankLe_iff_exists_mem_lowRankFactorSet P).mp hP with ⟨Q, R, g, hζ, rfl⟩
    exact ⟨Q, R, g, hζ, (uotObj_factoredCoupling_eq_ulotFactoredObj C a b τ₁ τ₂ hζ).symm⟩
  · rintro ⟨Q, R, g, hζ, rfl⟩
    refine ⟨factoredCoupling Q R g, ?_, uotObj_factoredCoupling_eq_ulotFactoredObj C a b τ₁ τ₂ hζ⟩
    rw [hasNonnegRankLe_iff_exists_mem_lowRankFactorSet]
    exact ⟨Q, R, g, hζ, rfl⟩

end LowRankTransport

section UlotValues

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The primal Unbalanced Low-rank Optimal Transport value
`ULOT_r(μ, ν) = inf_{P : rk₊(P) ≤ r} (⟨C, P⟩ + τ₁ KL(P 1_m | a) + τ₂ KL(Pᵀ 1_n | b))`. -/
def ulotPrimal (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (ρ : Type*) [Fintype ρ] : ℝ :=
  sInf (uotObj C a b τ₁ τ₂ '' {P | HasNonnegRankLe ρ P})

theorem ulotPrimal_def (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (ρ : Type*) [Fintype ρ] :
    ulotPrimal C a b τ₁ τ₂ ρ = sInf (uotObj C a b τ₁ τ₂ '' {P | HasNonnegRankLe ρ P}) := (rfl)

/-- The factored Unbalanced Low-rank Optimal Transport value
`ULOT_r(μ, ν) = inf_{(Q, R, g) ∈ Π_r} (ℒ_C(Q, R, g) + 𝒢_{a, b}(Q, R, g))`. -/
def ulotReformulated (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (ρ : Type*) [Fintype ρ] : ℝ :=
  sInf (ulotFactoredObj C a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ)

theorem ulotReformulated_def (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (ρ : Type*) [Fintype ρ] :
    ulotReformulated C a b τ₁ τ₂ ρ =
      sInf (ulotFactoredObj C a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ) := (rfl)

/-- **Reparameterization Theorem for ULOT**:
`ulotPrimal C a b τ₁ τ₂ ρ = ulotReformulated C a b τ₁ τ₂ ρ`. -/
theorem ulotPrimal_eq_ulotReformulated (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (ρ : Type*) [Fintype ρ] :
    ulotPrimal C a b τ₁ τ₂ ρ = ulotReformulated C a b τ₁ τ₂ ρ := by
  rw [ulotPrimal_def, ulotReformulated_def,
    image_uotObj_hasNonnegRankLe_eq_image_ulotFactoredObj]

/-- Nonnegativity and bounded-below guard for `uotObj`, `unbalancedOT`, `ulotPrimal`, and
`ulotReformulated` when `C ≥ 0`, `a, b > 0`, and `τ₁, τ₂ ≥ 0`. -/
theorem bddBelow_ulot (ρ : Type*) [Fintype ρ] {C : Matrix ι κ ℝ} (hC : IsNonnegMat C)
    {a : ι → ℝ} {b : κ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    (∀ P, IsNonnegMat P → 0 ≤ uotObj C a b τ₁ τ₂ P) ∧
      BddBelow (ulotFactoredObj C a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ) ∧
      (ulotFactoredObj C a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ).Nonempty ∧
      0 ≤ ulotReformulated C a b τ₁ τ₂ ρ := by
  have hnn := (bddBelow_unbalancedOT hC ha hb hτ₁ hτ₂).1
  have hbdd : BddBelow (ulotFactoredObj C a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨Q, R, g⟩, hζ, rfl⟩
    rw [← uotObj_factoredCoupling_eq_ulotFactoredObj C a b τ₁ τ₂ hζ]
    have hζ' := mem_lowRankFactorSet_iff.mp hζ
    exact hnn _ (isNonnegMat_factoredCoupling hζ'.1 hζ'.2.1 hζ'.2.2.1)
  have hne : (ulotFactoredObj C a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ).Nonempty :=
    ⟨_, ⟨(0, 0, 0), mem_lowRankFactorSet_iff.mpr
      ⟨isNonnegMat_iff.mpr fun _ _ ↦ le_rfl, isNonnegMat_iff.mpr fun _ _ ↦ le_rfl,
        isNonnegVec_iff.mpr fun _ ↦ le_rfl,
        by funext _; simp [Matrix.colSum_apply],
        by funext _; simp [Matrix.colSum_apply]⟩, rfl⟩⟩
  have hge : 0 ≤ ulotReformulated C a b τ₁ τ₂ ρ := by
    rw [ulotReformulated_def]
    refine le_csInf hne ?_
    rintro _ ⟨⟨Q, R, g⟩, hζ, rfl⟩
    rw [← uotObj_factoredCoupling_eq_ulotFactoredObj C a b τ₁ τ₂ hζ]
    have hζ' := mem_lowRankFactorSet_iff.mp hζ
    exact hnn _ (isNonnegMat_factoredCoupling hζ'.1 hζ'.2.1 hζ'.2.2.1)
  exact ⟨hnn, hbdd, hne, hge⟩

/-- Monotonicity `unbalancedOT C a b τ₁ τ₂ ≤ ulotPrimal C a b τ₁ τ₂ ρ`: restricting couplings
to nonnegative rank `≤ |ρ|` cannot decrease the unbalanced optimal transport value. -/
theorem unbalancedOT_le_ulotPrimal (ρ : Type*) [Fintype ρ] {C : Matrix ι κ ℝ}
    (hC : IsNonnegMat C) {a : ι → ℝ} {b : κ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    unbalancedOT C a b τ₁ τ₂ ≤ ulotPrimal C a b τ₁ τ₂ ρ := by
  rw [unbalancedOT_def, ulotPrimal_def]
  have hbdd := (bddBelow_unbalancedOT hC ha hb hτ₁ hτ₂).2.1
  have hsub : {P : Matrix ι κ ℝ | HasNonnegRankLe ρ P} ⊆ {P | IsNonnegMat P} :=
    fun _ hP ↦ hP.isNonnegMat
  have hne : (uotObj C a b τ₁ τ₂ '' {P | HasNonnegRankLe ρ P}).Nonempty := by
    rw [image_uotObj_hasNonnegRankLe_eq_image_ulotFactoredObj]
    exact (bddBelow_ulot ρ hC ha hb hτ₁ hτ₂).2.2.1
  exact csInf_le_csInf hbdd hne (Set.image_mono hsub)

end UlotValues

/-! ### 3. Source Erratum Counterexample for `\label{eq-lot}` and Non-Vacuity Witnesses -/

section WitnessesAndErratum

/-- **Non-equivalence of unnormalized diagonal / mismatched-marginal low-rank OT variants**:
on a concrete `Fin 2` instance with all-ones cost `C`, distinct positive simplices `a ≠ b ∈ Δ₂⁺`,
and `g ∈ Δ₂⁺`, taking `Q ∈ Π_{a, g}`, `R_a ∈ Π_{a, g}`, and `R_b ∈ Π_{b, g}` yields products
`Q diag(g) R_a ∉ Π_{a, b}` and `Q diag(g) R_b ∉ Π_{a, b}` whose inner products with `C` (and the
infima over both unnormalized product families) are strictly below `lowRankOT C a b (Fin 2) = 1`. -/
theorem exists_counterexample_eq_lot_printed :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (a b g : Fin 2 → ℝ)
      (Q R_a R_b : Matrix (Fin 2) (Fin 2) ℝ),
      IsNonnegMat C ∧ IsPosSimplexVec a ∧ IsPosSimplexVec b ∧ IsPosSimplexVec g ∧
      a ≠ b ∧
      Q ∈ Matrix.transportPolytope a g ∧
      R_a ∈ Matrix.transportPolytope a g ∧
      R_b ∈ Matrix.transportPolytope b g ∧
      (Q * Matrix.diagonal g * R_a) ∉ Matrix.transportPolytope a b ∧
      (Q * Matrix.diagonal g * R_b) ∉ Matrix.transportPolytope a b ∧
      ⟪C, Q * Matrix.diagonal g * R_a⟫_ℝ < lowRankOT C a b (Fin 2) ∧
      ⟪C, Q * Matrix.diagonal g * R_b⟫_ℝ < lowRankOT C a b (Fin 2) ∧
      sInf {v : ℝ | ∃ (Q' R' : Matrix (Fin 2) (Fin 2) ℝ) (g' : Fin 2 → ℝ),
        Q' ∈ Matrix.transportPolytope a g' ∧ R' ∈ Matrix.transportPolytope a g' ∧
        IsPosSimplexVec g' ∧ v = ⟪C, Q' * Matrix.diagonal g' * R'⟫_ℝ} ≠
          lowRankOT C a b (Fin 2) ∧
      sInf {v : ℝ | ∃ (Q' R' : Matrix (Fin 2) (Fin 2) ℝ) (g' : Fin 2 → ℝ),
        Q' ∈ Matrix.transportPolytope a g' ∧ R' ∈ Matrix.transportPolytope b g' ∧
        IsPosSimplexVec g' ∧ v = ⟪C, Q' * Matrix.diagonal g' * R'⟫_ℝ} ≠
          lowRankOT C a b (Fin 2) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let a : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let b : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  let g : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i l ↦ a i * g l
  let R_a : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j l ↦ a j * g l
  let R_b : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j l ↦ b j * g l
  have hC_nn : IsNonnegMat C := isNonnegMat_iff.mpr fun _ _ ↦ zero_le_one
  have ha : IsPosSimplexVec a := isPosSimplexVec_iff.mpr
    ⟨isPosVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [a],
      by simp [Fin.sum_univ_two, a]; norm_num⟩
  have hb : IsPosSimplexVec b := isPosSimplexVec_iff.mpr
    ⟨isPosVec_iff.mpr fun j ↦ by fin_cases j <;> norm_num [b],
      by simp [Fin.sum_univ_two, b]; norm_num⟩
  have hg : IsPosSimplexVec g := isPosSimplexVec_iff.mpr
    ⟨isPosVec_iff.mpr fun l ↦ by fin_cases l <;> norm_num [g],
      by simp [Fin.sum_univ_two, g]; norm_num⟩
  have hab : a ≠ b := by
    intro h
    have h0 := congr_fun h 0
    norm_num [a, b] at h0
  have hQ_tp : Q ∈ Matrix.transportPolytope a g := mem_transportPolytope_iff.mpr
    ⟨isNonnegMat_iff.mpr fun i l ↦ mul_nonneg (isNonnegVec_iff.mp ha.isNonnegVec i)
        (isNonnegVec_iff.mp hg.isNonnegVec l),
      funext fun i ↦ by simp [Matrix.rowSum_apply, Q, g, Fin.sum_univ_two]; ring,
      funext fun l ↦ by simp [Matrix.colSum_apply, Q, Fin.sum_univ_two, a]; ring⟩
  have hRa_tp : R_a ∈ Matrix.transportPolytope a g := hQ_tp
  have hRb_tp : R_b ∈ Matrix.transportPolytope b g := mem_transportPolytope_iff.mpr
    ⟨isNonnegMat_iff.mpr fun j l ↦ mul_nonneg (isNonnegVec_iff.mp hb.isNonnegVec j)
        (isNonnegVec_iff.mp hg.isNonnegVec l),
      funext fun j ↦ by simp [Matrix.rowSum_apply, R_b, g, Fin.sum_univ_two]; ring,
      funext fun l ↦ by simp [Matrix.colSum_apply, R_b, Fin.sum_univ_two, b]; ring⟩
  have hlot : lowRankOT C a b (Fin 2) = 1 := by
    have hP_mem : factoredCoupling Q R_b g ∈ lowRankBalancedSet a b (Fin 2) :=
      ⟨Q, R_b, g, hQ_tp, hRb_tp, hg, rfl⟩
    have hconst : ∀ P ∈ lowRankBalancedSet a b (Fin 2), ⟪C, P⟫_ℝ = 1 := by
      rintro P ⟨Q', R', g', hQ', hR', hg', rfl⟩
      have hm := (matMass_eq_of_mem_transportPolytope
        (factoredCoupling_mem_transportPolytope hQ' hR' hg'.isNonnegVec)).1
      have hC1 : ⟪C, factoredCoupling Q' R' g'⟫_ℝ = matMass (factoredCoupling Q' R' g') := by
        simp [matMass_def, C]
      rw [hC1, hm, vecMass_def, ha.sum_eq_one]
    rw [lowRankOT_def]
    refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
      ⟨1, ⟨factoredCoupling Q R_b g, hP_mem, hconst _ hP_mem⟩⟩ ?_
      (fun w hw ↦ ⟨1, ⟨factoredCoupling Q R_b g, hP_mem, hconst _ hP_mem⟩, hw⟩)
    rintro _ ⟨P, hP, rfl⟩
    dsimp only
    rw [hconst P hP]
  have hnot_tp_a : (Q * Matrix.diagonal g * R_a) ∉ Matrix.transportPolytope a b := by
    intro hmem
    have hrow := congr_fun (mem_transportPolytope_iff.mp hmem).2.1 0
    simp only [Matrix.rowSum_apply, Matrix.mul_apply, Q, R_a, g, a] at hrow
    norm_num [Fin.sum_univ_two] at hrow
  have hnot_tp_b : (Q * Matrix.diagonal g * R_b) ∉ Matrix.transportPolytope a b := by
    intro hmem
    have hrow := congr_fun (mem_transportPolytope_iff.mp hmem).2.1 0
    simp only [Matrix.rowSum_apply, Matrix.mul_apply, Q, R_b, g, a, b] at hrow
    norm_num [Fin.sum_univ_two] at hrow
  have hval_a : ⟪C, Q * Matrix.diagonal g * R_a⟫_ℝ = 1 / 4 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [C, Matrix.of_apply, Matrix.mul_apply, Q, R_a, g, a]
    norm_num [Fin.sum_univ_two]
  have hval_b : ⟪C, Q * Matrix.diagonal g * R_b⟫_ℝ = 1 / 4 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [C, Matrix.of_apply, Matrix.mul_apply, Q, R_b, g, a, b]
    norm_num [Fin.sum_univ_two]
  have hlt_a : ⟪C, Q * Matrix.diagonal g * R_a⟫_ℝ < lowRankOT C a b (Fin 2) := by
    rw [hval_a, hlot]
    norm_num
  have hlt_b : ⟪C, Q * Matrix.diagonal g * R_b⟫_ℝ < lowRankOT C a b (Fin 2) := by
    rw [hval_b, hlot]
    norm_num
  have hnonneg_prod : ∀ {Q' R' : Matrix (Fin 2) (Fin 2) ℝ} {g' : Fin 2 → ℝ},
      IsNonnegMat Q' → IsNonnegMat R' → IsNonnegVec g' →
      0 ≤ ⟪C, Q' * Matrix.diagonal g' * R'⟫_ℝ := by
    intro Q' R' g' hQ' hR' hg'
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (isNonnegMat_iff.mp hC_nn i j) ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun l _ ↦ ?_
    rw [Matrix.mul_diagonal]
    exact mul_nonneg (mul_nonneg (isNonnegMat_iff.mp hQ' i l) (isNonnegVec_iff.mp hg' l))
      (isNonnegMat_iff.mp hR' l j)
  have hbdd_a : BddBelow {v : ℝ | ∃ (Q' R' : Matrix (Fin 2) (Fin 2) ℝ) (g' : Fin 2 → ℝ),
      Q' ∈ Matrix.transportPolytope a g' ∧ R' ∈ Matrix.transportPolytope a g' ∧
      IsPosSimplexVec g' ∧ v = ⟪C, Q' * Matrix.diagonal g' * R'⟫_ℝ} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Q', R', g', hQ', hR', hg', rfl⟩
    exact hnonneg_prod (mem_transportPolytope_iff.mp hQ').1
      (mem_transportPolytope_iff.mp hR').1 hg'.isNonnegVec
  have hbdd_b : BddBelow {v : ℝ | ∃ (Q' R' : Matrix (Fin 2) (Fin 2) ℝ) (g' : Fin 2 → ℝ),
      Q' ∈ Matrix.transportPolytope a g' ∧ R' ∈ Matrix.transportPolytope b g' ∧
      IsPosSimplexVec g' ∧ v = ⟪C, Q' * Matrix.diagonal g' * R'⟫_ℝ} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Q', R', g', hQ', hR', hg', rfl⟩
    exact hnonneg_prod (mem_transportPolytope_iff.mp hQ').1
      (mem_transportPolytope_iff.mp hR').1 hg'.isNonnegVec
  have hinf_a : sInf {v : ℝ | ∃ (Q' R' : Matrix (Fin 2) (Fin 2) ℝ) (g' : Fin 2 → ℝ),
      Q' ∈ Matrix.transportPolytope a g' ∧ R' ∈ Matrix.transportPolytope a g' ∧
      IsPosSimplexVec g' ∧ v = ⟪C, Q' * Matrix.diagonal g' * R'⟫_ℝ} ≠
        lowRankOT C a b (Fin 2) :=
    ne_of_lt ((csInf_le hbdd_a ⟨Q, R_a, g, hQ_tp, hRa_tp, hg, rfl⟩).trans_lt hlt_a)
  have hinf_b : sInf {v : ℝ | ∃ (Q' R' : Matrix (Fin 2) (Fin 2) ℝ) (g' : Fin 2 → ℝ),
      Q' ∈ Matrix.transportPolytope a g' ∧ R' ∈ Matrix.transportPolytope b g' ∧
      IsPosSimplexVec g' ∧ v = ⟪C, Q' * Matrix.diagonal g' * R'⟫_ℝ} ≠
        lowRankOT C a b (Fin 2) :=
    ne_of_lt ((csInf_le hbdd_b ⟨Q, R_b, g, hQ_tp, hRb_tp, hg, rfl⟩).trans_lt hlt_b)
  exact ⟨C, a, b, g, Q, R_a, R_b, hC_nn, ha, hb, hg, hab, hQ_tp, hRa_tp, hRb_tp,
    hnot_tp_a, hnot_tp_b, hlt_a, hlt_b, hinf_a, hinf_b⟩

/-- Concrete `Fin 2` witness that the positive simplex `Δ_2⁺`, the positive low-rank factor set
`Π_r⁺`, and the balanced factored coupling `Q diag(1 / g) Rᵀ ∈ Π_{a, b}` are jointly inhabited on
non-degenerate `2 × 2` matrices. -/
theorem exists_posSimplexVec_and_posLowRankFactorSet_fin2 :
    ∃ (a b : Fin 2 → ℝ) (Q R : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ),
      IsPosSimplexVec a ∧ IsPosSimplexVec b ∧ IsPosSimplexVec g ∧
        (Q, R, g) ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) ∧
        factoredCoupling Q R g ∈ Matrix.transportPolytope a b := by
  let u : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 4
  have hu_pos : IsPosVec u := isPosVec_iff.mpr fun _ ↦ by norm_num [u]
  have hu : IsPosSimplexVec u := isPosSimplexVec_iff.mpr ⟨hu_pos, by simp [u]⟩
  have hM_pos : IsPosMat M := isPosMat_iff.mpr fun _ _ ↦ by norm_num [M]
  have hM_row : M.rowSum = u := funext fun i ↦ by simp [Matrix.rowSum_apply, M, u]; norm_num
  have hM_col : M.colSum = u := funext fun j ↦ by simp [Matrix.colSum_apply, M, u]; norm_num
  have hM_tp : M ∈ Matrix.transportPolytope u u :=
    mem_transportPolytope_iff.mpr ⟨hM_pos.isNonnegMat, hM_row, hM_col⟩
  refine ⟨u, u, M, M, u, hu, hu, hu, ?_,
    factoredCoupling_mem_transportPolytope hM_tp hM_tp hu.isNonnegVec⟩
  exact mem_posLowRankFactorSet_iff.mpr ⟨mem_lowRankFactorSet_iff.mpr
    ⟨hM_pos.isNonnegMat, hM_pos.isNonnegMat, hu.isNonnegVec, hM_col, hM_col⟩,
    hM_pos, hM_pos, hu_pos⟩

end WitnessesAndErratum

end Papers.arxiv_2305_19727
