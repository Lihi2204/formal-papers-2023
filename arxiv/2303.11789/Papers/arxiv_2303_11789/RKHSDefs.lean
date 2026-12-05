module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Zhang, Tao Li, Yan Chen, Qianyuan
   Long, "Decentralized Online Learning for Random Inverse Problems Over Graphs",
   arXiv:2303.11789 (v12), https://arxiv.org/abs/2303.11789v12. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Papers.arxiv_2303_11789.AlgorithmDefs

/-!
# Reproducing Kernel Hilbert Space Online Learning Definitions (`arXiv:2303.11789v12`)

This module formalizes the reproducing kernel Hilbert space (RKHS) feature sections, rank-1 tensor
product operators, point-evaluation forward operators, decentralized RKHS online learning updates,
natural filtrations, and Section 4 assumptions from Xiwei Zhang, Tao Li, Yan Chen, and Qianyuan
Long, *Decentralized Online Learning for Random Inverse Problems Over Graphs*
(`arXiv:2303.11789v12`, Section 4).

## Main declarations

- `Papers.arxiv_2303_11789.rkhsSec`, `rkhsRankOne`, `rkhsEvalOp`: feature sections `K_x`, rank-1
  operators `φ ⊗ ψ`, and evaluation forward operators `H_i(k)(f) = f(x_i(k))`.
- `Papers.arxiv_2303_11789.rkhsMeasurementSeq`, `rkhsIter`, `rkhsIter_eq_decentralizedIter`:
  RKHS measurement equation, decentralized RKHS online algorithm,
  and exact equivalence with `decentralizedIter`.
- `Papers.arxiv_2303_11789.rkhsFiltration`, `Assumption3`, `Assumption4`, `Assumption5`:
  natural filtration and standing RKHS assumptions.

## Source correspondence

- Section 4 (`ZLCL-arXiv-2026-3-30.tex` L1108–1240): , ,
  , , , .
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2303_11789

/-- Feature section `K_x ∈ H` of a scalar real reproducing kernel Hilbert space `[RKHS ℝ H X ℝ]`
(`K_x(y) = K(x, y)`, `ZLCL-arXiv-2026-3-30.tex` L1122). -/
noncomputable def rkhsSec (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x : X) : H :=
  RKHS.kerFun H x 1

theorem rkhsSec_def (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x : X) :
    rkhsSec H x = RKHS.kerFun H x 1 := by
  rfl

@[simp, grind =]
theorem inner_rkhsSec {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (f : H) (x : X) :
    ⟪f, rkhsSec H x⟫_ℝ = f x := by
  simp [rkhsSec_def]

@[simp, grind =]
theorem rkhsSec_apply {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x y : X) :
    rkhsSec H x y = RKHS.kernel H y x 1 :=
  RKHS.kerFun_apply (H := H) x 1 y

/-- Rank-1 operator `(φ ⊗ ψ)(f) := ⟪f, ψ⟫_K φ` on a real Hilbert space `H`
(`ZLCL-arXiv-2026-3-30.tex` L1199–1201). -/
noncomputable def rkhsRankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ ψ : H) : H →L[ℝ] H :=
  ContinuousLinearMap.smulRight (innerSL ℝ ψ) φ

@[simp, grind =]
theorem rkhsRankOne_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ ψ f : H) :
    rkhsRankOne φ ψ f = ⟪f, ψ⟫_ℝ • φ := by
  simp [rkhsRankOne, real_inner_comm]

/-- Point-evaluation forward operator `H_i(k)(f) = f(x_i(k))` in an RKHS
(`ZLCL-arXiv-2026-3-30.tex` L1124–1125). -/
noncomputable def rkhsEvalOp (H : Type*) {X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] (x : X) : H →L[ℝ] ℝ :=
  RKHS.eval H x

@[simp, grind =]
theorem rkhsEvalOp_apply (H : Type*) {X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] (x : X) (f : H) :
    rkhsEvalOp H x f = f x :=
  RKHS.eval_apply x f

@[simp]
theorem rkhsEvalOp_adjoint_apply {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (x : X) (c : ℝ) :
    (rkhsEvalOp H x).adjoint c = c • rkhsSec H x := by
  rw [rkhsEvalOp, ← RKHS.kerFun_eq_adjoint_eval, rkhsSec_def, ← map_smul, smul_eq_mul, mul_one]

@[simp]
theorem rkhsEvalOp_adjoint_comp_self {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (x : X) :
    (rkhsEvalOp H x).adjoint ∘L rkhsEvalOp H x = rkhsRankOne (rkhsSec H x) (rkhsSec H x) := by
  ext f
  simp [inner_rkhsSec]

/-- RKHS measurement sequence `y_i(k) = f₀(x_i(k)) + v_i(k)` (, L1242–1244). -/
def rkhsMeasurementSeq {Ω V H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (x : ℕ → V → Ω → X) (f₀ : H) (v : ℕ → V → Ω → ℝ)
    (k : ℕ) (ω : Ω) : PiLp 2 (fun _ : V ↦ ℝ) :=
  WithLp.toLp 2 fun i ↦ f₀ (x k i ω) + v k i ω

@[simp, grind =]
theorem rkhsMeasurementSeq_ofLp_apply {Ω V H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (x : ℕ → V → Ω → X) (f₀ : H) (v : ℕ → V → Ω → ℝ)
    (k : ℕ) (ω : Ω) (i : V) :
    (rkhsMeasurementSeq x f₀ v k ω).ofLp i = f₀ (x k i ω) + v k i ω := by
  rfl

/-- Decentralized online learning algorithm in `H_K` (, L1258–1261):
`f_i(k+1) = f_i(k) + a(k)(y_i(k) - f_i(k)(x_i(k))) K_{x_i(k)} +
  b(k) ∑_j a_{ij}(f_j(k) - f_i(k))`. -/
noncomputable def rkhsIter {Ω V H X : Type*} [Fintype V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (A : Matrix V V ℝ) (a b : ℕ → ℝ) (x : ℕ → V → Ω → X)
    (y : ℕ → Ω → PiLp 2 (fun _ : V ↦ ℝ)) (fInit : NodeSpace V H) : ℕ → Ω → NodeSpace V H
  | 0, _ => fInit
  | k + 1, ω =>
      let fk := rkhsIter A a b x y fInit k ω
      WithLp.toLp 2 fun i ↦
        fk.ofLp i + a k • ((y k ω).ofLp i - fk.ofLp i (x k i ω)) • rkhsSec H (x k i ω) +
          b k • ∑ j : V, A i j • (fk.ofLp j - fk.ofLp i)

@[simp, grind =]
theorem rkhsIter_zero {Ω V H X : Type*} [Fintype V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (A : Matrix V V ℝ) (a b : ℕ → ℝ) (x : ℕ → V → Ω → X)
    (y : ℕ → Ω → PiLp 2 (fun _ : V ↦ ℝ)) (fInit : NodeSpace V H) (ω : Ω) :
    rkhsIter A a b x y fInit 0 ω = fInit := by
  rfl

theorem rkhsIter_ofLp_succ {Ω V H X : Type*} [Fintype V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (A : Matrix V V ℝ) (a b : ℕ → ℝ) (x : ℕ → V → Ω → X)
    (y : ℕ → Ω → PiLp 2 (fun _ : V ↦ ℝ)) (fInit : NodeSpace V H) (k : ℕ) (ω : Ω) (i : V) :
    (rkhsIter A a b x y fInit (k + 1) ω).ofLp i =
      (rkhsIter A a b x y fInit k ω).ofLp i +
        a k • ((y k ω).ofLp i - (rkhsIter A a b x y fInit k ω).ofLp i (x k i ω)) •
          rkhsSec H (x k i ω) +
        b k • ∑ j : V, A i j •
          ((rkhsIter A a b x y fInit k ω).ofLp j - (rkhsIter A a b x y fInit k ω).ofLp i) := by
  rfl

/-- Equivalence between `rkhsIter` and `decentralizedIter`
under the evaluation forward operator `H_i(k) = rkhsEvalOp H (x_i(k))`. -/
theorem rkhsIter_eq_decentralizedIter {Ω V H X : Type*} [Fintype V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (A : Matrix V V ℝ) (a b : ℕ → ℝ) (x : ℕ → V → Ω → X)
    (y : ℕ → Ω → PiLp 2 (fun _ : V ↦ ℝ)) (fInit : NodeSpace V H) (k : ℕ) (ω : Ω) :
    rkhsIter A a b x y fInit k ω =
      decentralizedIter A a b (fun s i ω' ↦ rkhsEvalOp H (x s i ω')) y fInit k ω := by
  induction k generalizing ω with
  | zero => simp
  | succ k ih =>
    ext i
    rw [rkhsIter_ofLp_succ, decentralizedIter_ofLp_succ, ih ω]
    simp [rkhsEvalOp_adjoint_apply]

/-- Natural filtration of the RKHS online algorithm (`ZLCL-arXiv-2026-3-30.tex` L1229–1234,
, pointwise evaluation form equivalent to `algFiltration`):
`F(k) = ⨆_{s ≤ k} ⨆_{i ∈ V} ((⨆_{f ∈ H} σ(f(x_i(s)); τ_N(ℝ))) ⊔ σ(v_i(s); τ_N(ℝ)))`. -/
def rkhsFiltration {Ω V H X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (x : ℕ → V → Ω → X) (v : ℕ → V → Ω → ℝ)
    (hx : ∀ s i (f : H), @Measurable Ω ℝ mΩ (@borel ℝ inferInstance) (fun ω ↦ f (x s i ω)))
    (hv : ∀ s i, @Measurable Ω ℝ mΩ (@borel ℝ inferInstance) (v s i)) :
    Filtration ℕ mΩ where
  seq k := ⨆ s ≤ k, ⨆ i : V,
    ((⨆ f : H, genSigma (inferInstance : TopologicalSpace ℝ) (fun ω ↦ f (x s i ω))) ⊔
      genSigma (inferInstance : TopologicalSpace ℝ) (v s i))
  mono' _ _ hij := biSup_mono fun _ hs ↦ hs.trans hij
  le' _ := iSup₂_le fun s _ ↦ iSup_le fun i ↦ by
    simp only [genSigma_def]
    exact sup_le (iSup_le fun f ↦ (hx s i f).comap_le) ((hv s i).comap_le)

@[simp, grind =]
theorem rkhsFiltration_apply {Ω V H X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (x : ℕ → V → Ω → X) (v : ℕ → V → Ω → ℝ)
    (hx : ∀ s i (f : H), @Measurable Ω ℝ mΩ (@borel ℝ inferInstance) (fun ω ↦ f (x s i ω)))
    (hv : ∀ s i, @Measurable Ω ℝ mΩ (@borel ℝ inferInstance) (v s i)) (k : ℕ) :
    rkhsFiltration x v hx hv k =
      ⨆ s ≤ k, ⨆ i : V,
        ((⨆ f : H, genSigma (inferInstance : TopologicalSpace ℝ) (fun ω ↦ f (x s i ω))) ⊔
          genSigma (inferInstance : TopologicalSpace ℝ) (v s i)) := by
  rfl

/-- Assumption 4.2 (, L1215–1217): the input sequence `{x_i(k)}` of random
elements in `(X, τ)` and the scalar noise sequence `{v_i(k)}` are mutually independent. -/
def Assumption3 {Ω V X : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace X]
    (P : Measure Ω) (x : ℕ → V → Ω → X) (v : ℕ → V → Ω → ℝ) : Prop :=
  (∀ k i, IsRandomElement P (inferInstance : TopologicalSpace X) (x k i)) ∧
    (∀ k i, IsNormRandomElement P (v k i)) ∧
    Indep
      (⨆ (k : ℕ) (i : V), genSigma (inferInstance : TopologicalSpace X) (x k i))
      (⨆ (k : ℕ) (i : V), genSigma (inferInstance : TopologicalSpace ℝ) (v k i)) P

@[simp, grind =]
theorem assumption3_iff {Ω V X : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace X]
    {P : Measure Ω} {x : ℕ → V → Ω → X} {v : ℕ → V → Ω → ℝ} :
    Assumption3 P x v ↔
      (∀ k i, IsRandomElement P (inferInstance : TopologicalSpace X) (x k i)) ∧
        (∀ k i, IsNormRandomElement P (v k i)) ∧
        Indep
          (⨆ (k : ℕ) (i : V), genSigma (inferInstance : TopologicalSpace X) (x k i))
          (⨆ (k : ℕ) (i : V), genSigma (inferInstance : TopologicalSpace ℝ) (v k i)) P := by
  rfl

/-- Assumption 4.3 (, L1237–1239): for each node `i ∈ V`, `{v_i(k), F(k)}` is
a martingale-difference sequence and `max_{i ∈ V} sup_{k ≥ 0} E[|v_i(k)|^2 | F(k-1)] ≤ β` a.s. -/
def Assumption4 {Ω V : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (v : ℕ → V → Ω → ℝ) : Prop :=
  (∀ i : V, IsMartingaleDiffSeq P ℱ (fun k ↦ v k i)) ∧
    (∀ k i, MemLp (v k i) 2 P) ∧
    ∃ β : ℝ, 0 < β ∧ ∀ (i : V) (k : ℕ), P[fun ω ↦ ‖v k i ω‖ ^ 2 | prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ β

@[simp, grind =]
theorem assumption4_iff {Ω V : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {v : ℕ → V → Ω → ℝ} :
    Assumption4 P ℱ v ↔
      (∀ i : V, IsMartingaleDiffSeq P ℱ (fun k ↦ v k i)) ∧
        (∀ k i, MemLp (v k i) 2 P) ∧
        ∃ β : ℝ, 0 < β ∧
          ∀ (i : V) (k : ℕ), P[fun ω ↦ ‖v k i ω‖ ^ 2 | prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ β := by
  rfl

/-- Assumption 4.1 (, L1209–1211): `sup_{x ∈ X} K(x, x) < ∞`, guarded via
`BddAbove` on `Set.range (fun x ↦ K(x, x))`. -/
def Assumption5 (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] : Prop :=
  BddAbove (Set.range fun x : X ↦ RKHS.kernel H x x 1)

@[simp, grind =]
theorem assumption5_iff {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] :
    Assumption5 H ↔ BddAbove (Set.range fun x : X ↦ RKHS.kernel H x x 1) := by
  rfl

end Papers.arxiv_2303_11789
