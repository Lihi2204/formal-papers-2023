module

/- Source paper attribution (adapted work): Shourya Bose, Kejun Chen, and Yu Zhang,
"On LinDistFlow Model Congestion Pricing: Bounding the Changes in Power Tariffs",
arXiv:2305.00400 (2023-04-30), https://arxiv.org/abs/2305.00400.
Copyright © 2023 Shourya Bose, Kejun Chen, and Yu Zhang.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
AI-generated Lean 4 adaptation with no author endorsement. -/

public import Papers.arxiv_2305_00400.MarginalPricing

/-!
# Counterexamples for Dual Reactive Stationarity and Load Index Range in `arXiv:2305.00400v1`

This module constructs counterexamples on canonical radial networks (`case4baNetwork` and a 4-bus
out-star network `outStarNetwork`) with branch-impedance OPF instances
(`LinDistFlowOpf.ofBranchImpedances`) documenting two formalization notes for Bose, Chen, and Zhang
(`arXiv:2305.00400v1`, compiled `ISIECameraReady.tex` before `\end{document}`):

1. **Dual reactive stationarity (`\label{lem:dual}`, `\eqref{eqc2}`, line 303)**:
   `M_qᵀ λ + β_ub - β_lb - ∑ φ_i t_i = 0` mixes dimensions `n_g` and `2 n_l` (e.g., `1 ≠ 4` on
   `case4baNetwork`), and even on `outStarNetwork` where `n_g = 2 = 2 n_l` via
   `outStarGenLoadEquiv`, the literal `tVec` dual equation violates weak duality (`0 < 8`).
2. **Load-demand index range `i ∈ [n]` in Theorem 1 (`\label{prop:1}`, line 394)**:
   for every radial network containing at least one generator bus (`erratum_load_index_lt_n`),
   `n_l < n` and `2 n_l < n_l + n`, exemplified by `n_l = 2 < 3 = n` on `case4baNetwork`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2305_00400`:
- `LiteralReactiveStationarity`, `literalReactiveStationarity_def`,
  `LinDistFlowOpf.LiteralDualFeasible`, `LinDistFlowOpf.literalDualFeasible_def`.
- `erratum_case4ba_dual_dim_mismatch`, `outStarDigraph`, `outStarDigraph_def`,
  `outStarDigraph_adj`, `isRootedTree_outStar`, `outStarNetwork`, `outStarNetwork_def`,
  `outStarNetwork_isGen`, `outStarNetwork_resistance`, `outStarNetwork_reactance`,
  `outStarGenLoadEquiv`, `outStarOpf`, `erratum_eqc2_tVec_fails_weak_duality`.
- `erratum_load_index_lt_n`, `erratum_case4ba_load_index_out_of_bounds`.

## Source correspondence

`ISIECameraReady.tex` (`arXiv:2305.00400v1`, compiled text before
`\end{document}`):
- Lemma 3 (`\label{lem:dual}`, `\eqref{eqc2}`, line 303): dual reactive stationarity term
  `-\sum_i \phi_i t_i` versus the dimensionally and dual-consistent term `-\sum_i \phi_i r_i`.
- Theorem 1 (`\label{prop:1}`, line 394): load-demand coordinate index range `i ∈ [n]` versus
  `i ∈ [n_l]`.

## Formalization notes

- The repaired dual formulation in `Defs.lean` (`LinDistFlowOpf.DualFeasible`) and `Duality.lean`
  uses `-\sum_i \phi_i r_i`, for which weak and strong duality hold.
- The load marginal cost bounds in `MarginalPricing.lean` quantify over load buses `l : LoadBus N`
  (equivalently `i ∈ [n_l]`) for both real (`Sum.inl l`) and reactive (`Sum.inr l`) coordinates of
  `LoadDemand N`.
-/

@[expose] public section

namespace Papers.arxiv_2305_00400

open Finset Matrix Relation
open scoped BigOperators InnerProductSpace

/-! ### 1. Literal `\eqref{eqc2}` (`t_i` vs `r_i`) dimension mismatch and weak-duality failure -/

/-- Literal reactive stationarity condition (`M_qᵀ λ + β_ub - β_lb - ∑_i φ_i (t_i ∘ e) = 0`)
identifying `GenBus N` with `LoadBus N ⊕ LoadBus N` via `e` instead of pairing `φ_i` with `r_i`. -/
noncomputable def LiteralReactiveStationarity {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (e : GenBus N ≃ LoadBus N ⊕ LoadBus N)
    (Γ : DualMultipliers N) : Prop :=
  P.linMqᵀ *ᵥ Γ.lam + Γ.betaUb - Γ.betaLb -
      (∑ i : Fin n, Γ.phi i • fun g : GenBus N ↦ (N.tVec i).ofLp (e g)) = 0

theorem literalReactiveStationarity_def {n : ℕ} {N : RadialNetwork n} (P : LinDistFlowOpf N)
    (e : GenBus N ≃ LoadBus N ⊕ LoadBus N) (Γ : DualMultipliers N) :
    LiteralReactiveStationarity P e Γ =
      (P.linMqᵀ *ᵥ Γ.lam + Γ.betaUb - Γ.betaLb -
        (∑ i : Fin n, Γ.phi i • fun g : GenBus N ↦ (N.tVec i).ofLp (e g)) = 0) := rfl

/-- Dual feasibility predicate substituting `LiteralReactiveStationarity P e Γ` (`t_i ∘ e`) for the
reactive stationarity condition with `-∑_i φ_i r_i`. -/
noncomputable def LinDistFlowOpf.LiteralDualFeasible {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (e : GenBus N ≃ LoadBus N ⊕ LoadBus N)
    (Γ : DualMultipliers N) : Prop :=
  P.tildeCg.ofLp + P.linMpᵀ *ᵥ Γ.lam + Γ.alphaUb - Γ.alphaLb -
      (∑ i : Fin n, Γ.theta i • (N.rVec i).ofLp) = 0 ∧
  LiteralReactiveStationarity P e Γ ∧
  (∀ i : Fin n, ‖WithLp.toLp 2 (Γ.theta i, Γ.phi i)‖ ≤ Γ.mu i) ∧
  (∀ r : LinConsIdx n, 0 ≤ Γ.lam r) ∧
  (∀ g : GenBus N, 0 ≤ Γ.alphaLb g ∧ 0 ≤ Γ.alphaUb g ∧ 0 ≤ Γ.betaLb g ∧ 0 ≤ Γ.betaUb g) ∧
  (∀ i : Fin n, 0 ≤ Γ.mu i)

theorem LinDistFlowOpf.literalDualFeasible_def {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (e : GenBus N ≃ LoadBus N ⊕ LoadBus N)
    (Γ : DualMultipliers N) :
    P.LiteralDualFeasible e Γ =
      (P.tildeCg.ofLp + P.linMpᵀ *ᵥ Γ.lam + Γ.alphaUb - Γ.alphaLb -
          (∑ i : Fin n, Γ.theta i • (N.rVec i).ofLp) = 0 ∧
        LiteralReactiveStationarity P e Γ ∧
        (∀ i : Fin n, ‖WithLp.toLp 2 (Γ.theta i, Γ.phi i)‖ ≤ Γ.mu i) ∧
        (∀ r : LinConsIdx n, 0 ≤ Γ.lam r) ∧
        (∀ g : GenBus N, 0 ≤ Γ.alphaLb g ∧ 0 ≤ Γ.alphaUb g ∧ 0 ≤ Γ.betaLb g ∧ 0 ≤ Γ.betaUb g) ∧
        (∀ i : Fin n, 0 ≤ Γ.mu i)) := rfl

private lemma case4ba_card_gen : Fintype.card (GenBus case4baNetwork) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨0, by rw [case4baNetwork_isGen]; rfl⟩, fun ⟨i, hi⟩ ↦ Subtype.ext ?_⟩
  rw [case4baNetwork_isGen] at hi
  fin_cases i <;> simp_all

private lemma case4ba_card_load : Fintype.card (LoadBus case4baNetwork) = 2 := by
  let l1 : LoadBus case4baNetwork := ⟨1, by rw [case4baNetwork_isGen]; rfl⟩
  let l2 : LoadBus case4baNetwork := ⟨2, by rw [case4baNetwork_isGen]; rfl⟩
  have h12 : l1 ≠ l2 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have heq : (Finset.univ : Finset (LoadBus case4baNetwork)) = {l1, l2} := by
    ext ⟨i, hi⟩; rw [case4baNetwork_isGen] at hi
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      l1, l2, true_iff]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp at hi ⊢
  exact (congrArg Finset.card heq).trans (Finset.card_pair h12)

/-- On `case4baNetwork`, `GenBus` has cardinality `1` while `LoadBus ⊕ LoadBus` has cardinality
`4`, so combining `M_qᵀ λ + β_ub - β_lb` directly with `t_i` mixes incompatible dimensions. -/
theorem erratum_case4ba_dual_dim_mismatch :
    Fintype.card (GenBus case4baNetwork) = 1 ∧
      Fintype.card (LoadBus case4baNetwork ⊕ LoadBus case4baNetwork) = 4 ∧
      IsEmpty (GenBus case4baNetwork ≃ LoadBus case4baNetwork ⊕ LoadBus case4baNetwork) := by
  have hsum : Fintype.card (LoadBus case4baNetwork ⊕ LoadBus case4baNetwork) = 4 := by
    rw [Fintype.card_sum, case4ba_card_load]
  refine ⟨case4ba_card_gen, hsum, ⟨fun e ↦ ?_⟩⟩
  have hcard := Fintype.card_congr e
  rw [case4ba_card_gen, hsum] at hcard
  exact absurd hcard (by decide)

/-- Directed 4-bus out-star graph rooted at slack bus `0`: arcs `0 → 1`, `0 → 2`, and `0 → 3`. -/
def outStarDigraph : Digraph (Fin 4) where
  Adj u v := u = 0 ∧ v ≠ 0

lemma outStarDigraph_def : outStarDigraph = ⟨fun u v ↦ u = 0 ∧ v ≠ 0⟩ := rfl

@[simp, grind =]
theorem outStarDigraph_adj (u v : Fin 4) :
    outStarDigraph.Adj u v ↔ u = 0 ∧ v ≠ 0 := .rfl

private theorem isOriented_outStar : outStarDigraph.IsOriented := by
  intro u v huv hvu
  exact huv.2 hvu.1

/-- `outStarDigraph` is a rooted tree. -/
theorem isRootedTree_outStar : outStarDigraph.IsRootedTree := by
  refine ⟨⟨isOriented_outStar, ?_⟩, fun v u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  · have hconn : outStarDigraph.toSimpleGraphInclusive.Connected := ⟨fun u v ↦ by
      have h0 : ∀ x : Fin 4, outStarDigraph.toSimpleGraphInclusive.Reachable 0 x := fun x ↦ by
        rcases eq_or_ne x 0 with rfl | hx
        · exact SimpleGraph.Reachable.refl 0
        · exact SimpleGraph.Adj.reachable (by simp [Digraph.toSimpleGraphInclusive,
            SimpleGraph.fromRel_adj, hx, hx.symm])
      exact (h0 u).symm.trans (h0 v)⟩
    have hcard : Nat.card outStarDigraph.toSimpleGraphInclusive.edgeSet + 1 =
        Nat.card (Fin 4) := by
      classical
      have hor : outStarDigraph.IsOrientationOf outStarDigraph.toSimpleGraphInclusive :=
        ⟨isOriented_outStar, rfl⟩
      have harc : outStarDigraph.arcCount = 3 := by
        rw [Digraph.arcCount_eq_card_filter]
        have hset :
            Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ outStarDigraph.Adj p.1 p.2) =
              {((0 : Fin 4), (1 : Fin 4)), ((0 : Fin 4), (2 : Fin 4)),
                ((0 : Fin 4), (3 : Fin 4))} := by
          ext ⟨a, b⟩
          fin_cases a <;> fin_cases b <;> simp
        rw [hset]
        decide
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        ← hor.arcCount_eq_card_edgeFinset, harc, Fintype.card_fin]
    exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩
  · simp only [Digraph.mem_inNeighborSet_iff, outStarDigraph_adj] at hu₁ hu₂
    exact hu₁.1.trans hu₂.1.symm

/-- 4-bus out-star radial network with two generator buses (`0, 1 : Fin 3`), one load bus
(`2 : Fin 3`), and uniform branch impedance `0.003 + j 0.006`. -/
noncomputable def outStarNetwork : RadialNetwork 3 where
  digraph := outStarDigraph
  isRootedTree := isRootedTree_outStar
  slack_isSource u hu := hu.2 rfl
  isGen i := i != 2
  resistance _ := 3 / 1000
  reactance _ := 6 / 1000
  resistance_nonneg _ := by norm_num
  reactance_nonneg _ := by norm_num

theorem outStarNetwork_def :
    outStarNetwork =
      { digraph := outStarDigraph
        isRootedTree := isRootedTree_outStar
        slack_isSource := fun _ hu ↦ hu.2 rfl
        isGen := fun i ↦ i != 2
        resistance := fun _ ↦ 3 / 1000
        reactance := fun _ ↦ 6 / 1000
        resistance_nonneg := fun _ ↦ by norm_num
        reactance_nonneg := fun _ ↦ by norm_num } := rfl

@[simp, grind =]
theorem outStarNetwork_isGen (i : Fin 3) : outStarNetwork.isGen i = (i != 2) := rfl

@[simp, grind =]
theorem outStarNetwork_resistance (i : Fin 3) : outStarNetwork.resistance i = 3 / 1000 := rfl

@[simp, grind =]
theorem outStarNetwork_reactance (i : Fin 3) : outStarNetwork.reactance i = 6 / 1000 := rfl

private def osg₀ : GenBus outStarNetwork := ⟨0, by rw [outStarNetwork_isGen]; rfl⟩
private def osg₁ : GenBus outStarNetwork := ⟨1, by rw [outStarNetwork_isGen]; rfl⟩
private def osl₀ : LoadBus outStarNetwork := ⟨2, by rw [outStarNetwork_isGen]; rfl⟩

/-- Explicit bijection `GenBus outStarNetwork ≃ LoadBus outStarNetwork ⊕ LoadBus outStarNetwork`
(`n_g = 2 = 2 n_l`). -/
def outStarGenLoadEquiv :
    GenBus outStarNetwork ≃ LoadBus outStarNetwork ⊕ LoadBus outStarNetwork where
  toFun g :=
    if g.1 = 0 then .inl ⟨2, by rw [outStarNetwork_isGen]; rfl⟩
    else .inr ⟨2, by rw [outStarNetwork_isGen]; rfl⟩
  invFun := Sum.elim
    (fun _ ↦ ⟨0, by rw [outStarNetwork_isGen]; rfl⟩)
    (fun _ ↦ ⟨1, by rw [outStarNetwork_isGen]; rfl⟩)
  left_inv g := by
    rcases g with ⟨i, hi⟩
    rw [outStarNetwork_isGen] at hi
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rfl
    · rfl
    · simp at hi
  right_inv u := by
    rcases u with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rw [outStarNetwork_isGen] at hi <;>
      { have hi2 : i = 2 := by fin_cases i <;> simp_all
        subst hi2; rfl }

private lemma outStarGenLoadEquiv_osg₀ : outStarGenLoadEquiv osg₀ = .inl osl₀ := rfl
private lemma outStarGenLoadEquiv_osg₁ : outStarGenLoadEquiv osg₁ = .inr osl₀ := rfl

/-- Canonical branch-impedance LDF-OPF on `outStarNetwork` (`v₀ = 1`, `v ∈ [0.9, 1.1]`, `c̃_g = 1`,
`p_g ∈ [0, 1]`, `q_g ∈ [5, 6]`). -/
noncomputable def outStarOpf : LinDistFlowOpf outStarNetwork :=
  LinDistFlowOpf.ofBranchImpedances outStarNetwork
    1 (fun _ ↦ 9 / 10) (fun _ ↦ 11 / 10) (fun _ ↦ 1) 0
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 5) (fun _ ↦ 6)
    (-100) 100 (-100) 100

private lemma outStar_genBus_cases (g : GenBus outStarNetwork) : g = osg₀ ∨ g = osg₁ := by
  rcases g with ⟨i, hi⟩; rw [outStarNetwork_isGen] at hi
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hi (by decide)

private lemma outStar_loadBus_eq (l : LoadBus outStarNetwork) : l = osl₀ := by
  rcases l with ⟨i, hi⟩; rw [outStarNetwork_isGen] at hi
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    first | rfl | exact absurd hi (by decide)

private lemma outStar_sum_gen (f : GenBus outStarNetwork → ℝ) :
    ∑ g : GenBus outStarNetwork, f g = f osg₀ + f osg₁ := by
  have hne : osg₀ ≠ osg₁ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  rw [← Finset.sum_pair hne]
  exact Finset.sum_congr (Finset.eq_univ_iff_forall.mpr fun _ ↦ by simp) fun _ _ ↦ rfl

private lemma outStar_flowMatrix_apply (i j : Fin 3) :
    outStarNetwork.flowMatrix i j = if i = j then -1 else 0 := by
  rw [outStarNetwork.flowMatrix_apply_eq_ite]
  have hdig : outStarNetwork.digraph = outStarDigraph := by rw [outStarNetwork_def]
  have hsrc : outStarNetwork.digraph.IsSource 0 := outStarNetwork.slack_isSource
  have hiff : ReflTransGen outStarNetwork.digraph.Adj i.succ j.succ ↔ i = j := by
    constructor
    · intro h
      rcases h.cases_tail with heq | ⟨u, hiu, huj⟩
      · exact Fin.succ_inj.mp heq.symm
      · rw [hdig, outStarDigraph_adj] at huj
        exact absurd (hsrc.eq_of_reflTransGen (huj.1 ▸ hiu)) (Fin.succ_ne_zero i)
    · rintro rfl; exact ReflTransGen.refl
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left (hiff.mpr rfl), ite_eq_left rfl]
  · rw [ite_eq_right (mt hiff.mp hij), ite_eq_right hij]

private lemma outStar_canonicalR_apply (i j : Fin 3) :
    outStarNetwork.canonicalR i j = if i = j then 3 / 500 else 0 := by
  rw [outStarNetwork.canonicalR_def]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    outStarNetwork_resistance, smul_eq_mul, Fin.sum_univ_three]
  simp_rw [outStar_flowMatrix_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma outStar_canonicalX_apply (i j : Fin 3) :
    outStarNetwork.canonicalX i j = if i = j then 3 / 250 else 0 := by
  rw [outStarNetwork.canonicalX_def]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    outStarNetwork_reactance, smul_eq_mul, Fin.sum_univ_three]
  simp_rw [outStar_flowMatrix_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma outStarOpf_R : outStarOpf.R = outStarNetwork.canonicalR := rfl
private lemma outStarOpf_X : outStarOpf.X = outStarNetwork.canonicalX := rfl
private lemma outStarOpf_v0 : outStarOpf.v0 = 1 := rfl
private lemma outStarOpf_vMin : outStarOpf.vMin = fun _ ↦ 9 / 10 := rfl
private lemma outStarOpf_vMax : outStarOpf.vMax = fun _ ↦ 11 / 10 := rfl
private lemma outStarOpf_cGen : outStarOpf.cGen = fun _ ↦ 1 := rfl
private lemma outStarOpf_cSlack : outStarOpf.cSlack = 0 := rfl
private lemma outStarOpf_pgMin : outStarOpf.pgMin = fun _ ↦ 0 := rfl
private lemma outStarOpf_pgMax : outStarOpf.pgMax = fun _ ↦ 1 := rfl
private lemma outStarOpf_qgMin : outStarOpf.qgMin = fun _ ↦ 5 := rfl
private lemma outStarOpf_qgMax : outStarOpf.qgMax = fun _ ↦ 6 := rfl
private lemma outStarOpf_psMin : outStarOpf.psMin = -100 := rfl
private lemma outStarOpf_psMax : outStarOpf.psMax = 100 := rfl
private lemma outStarOpf_qsMin : outStarOpf.qsMin = -100 := rfl
private lemma outStarOpf_qsMax : outStarOpf.qsMax = 100 := rfl

private lemma outStarOpf_linCons_strict_zero {pg qg : GenVec outStarNetwork}
    (hp0 : 0 ≤ pg.ofLp osg₀ ∧ pg.ofLp osg₀ ≤ 1)
    (hp1 : 0 ≤ pg.ofLp osg₁ ∧ pg.ofLp osg₁ ≤ 1)
    (hq0 : 5 ≤ qg.ofLp osg₀ ∧ qg.ofLp osg₀ ≤ 6)
    (hq1 : 5 ≤ qg.ofLp osg₁ ∧ qg.ofLp osg₁ ≤ 6) :
    ∀ r : LinConsIdx 3,
      (outStarOpf.linMp *ᵥ pg.ofLp + outStarOpf.linMq *ᵥ qg.ofLp) r <
        (outStarOpf.linG *ᵥ (0 : LoadDemand outStarNetwork).ofLp + outStarOpf.linH) r := by
  intro r
  have hg0 : osg₀.1 = 0 := rfl
  have hg1 : osg₁.1 = 1 := rfl
  rcases r with k | k | f4
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, outStar_sum_gen, PiLp.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, outStarOpf.linMp_inl, outStarOpf.linMq_inl,
      outStarOpf.linH_inl, outStarOpf_R, outStarOpf_X, outStarOpf_v0, outStarOpf_vMax]
    rw [hg0, hg1]
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      simp [outStar_canonicalR_apply, outStar_canonicalX_apply] <;> linarith
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, outStar_sum_gen, PiLp.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, outStarOpf.linMp_inr_inl,
      outStarOpf.linMq_inr_inl, outStarOpf.linH_inr_inl, outStarOpf_R, outStarOpf_X,
      outStarOpf_v0, outStarOpf_vMin]
    rw [hg0, hg1]
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      simp [outStar_canonicalR_apply, outStar_canonicalX_apply] <;> linarith
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, outStar_sum_gen, PiLp.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add]
    rcases (by fin_cases f4 <;> simp : f4 = 0 ∨ f4 = 1 ∨ f4 = 2 ∨ f4 = 3) with
      rfl | rfl | rfl | rfl
    · simp only [outStarOpf.linMp_inr_inr_zero, outStarOpf.linMq_inr_inr_zero,
        outStarOpf.linH_inr_inr_zero, outStarOpf_psMax]; linarith
    · simp only [outStarOpf.linMp_inr_inr_one, outStarOpf.linMq_inr_inr_one,
        outStarOpf.linH_inr_inr_one, outStarOpf_psMin]; linarith
    · simp only [outStarOpf.linMp_inr_inr_two, outStarOpf.linMq_inr_inr_two,
        outStarOpf.linH_inr_inr_two, outStarOpf_qsMax]; linarith
    · simp only [outStarOpf.linMp_inr_inr_three, outStarOpf.linMq_inr_inr_three,
        outStarOpf.linH_inr_inr_three, outStarOpf_qsMin]; linarith

private lemma outStar_branchFlows_zero (pg qg : GenVec outStarNetwork) :
    outStarNetwork.branchFlowVec 0 pg qg 0 = WithLp.toLp 2 (-pg.ofLp osg₀, -qg.ofLp osg₀) ∧
      outStarNetwork.branchFlowVec 1 pg qg 0 = WithLp.toLp 2 (-pg.ofLp osg₁, -qg.ofLp osg₁) ∧
      outStarNetwork.branchFlowVec 2 pg qg 0 = WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) := by
  have hev : ∀ i : Fin 3,
      outStarNetwork.branchRealFlow i pg 0 =
          outStarNetwork.flowMatrix i 0 * pg.ofLp osg₀ +
            outStarNetwork.flowMatrix i 1 * pg.ofLp osg₁ ∧
        outStarNetwork.branchImagFlow i qg 0 =
          outStarNetwork.flowMatrix i 0 * qg.ofLp osg₀ +
            outStarNetwork.flowMatrix i 1 * qg.ofLp osg₁ := fun i ↦ by
    have hg0 : osg₀.1 = 0 := rfl
    have hg1 : osg₁.1 = 1 := rfl
    refine ⟨?_, ?_⟩
    · rw [outStarNetwork.branchRealFlow_def, PiLp.inner_apply, outStar_sum_gen]
      simp [RCLike.inner_apply, conj_trivial, hg0, hg1, mul_comm]
    · rw [outStarNetwork.branchImagFlow_def, PiLp.inner_apply, outStar_sum_gen]
      simp [RCLike.inner_apply, conj_trivial, hg0, hg1, mul_comm]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [outStarNetwork.branchFlowVec_def, (hev _).1, (hev _).2,
      outStar_flowMatrix_apply] <;> simp

private lemma norm_pair_le_add (a b : ℝ) : ‖WithLp.toLp 2 (a, b)‖ ≤ |a| + |b| := by
  have hsplit : WithLp.toLp 2 (a, b) = WithLp.toLp 2 (a, (0 : ℝ)) + WithLp.toLp 2 ((0 : ℝ), b) := by
    rw [← WithLp.toLp_add]; simp
  rw [hsplit]
  refine (norm_add_le _ _).trans_eq ?_
  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, Real.norm_eq_abs, Real.norm_eq_abs]

private lemma norm_zero_pair_zero : ‖WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))‖ = 0 := by
  change ‖(0 : WithLp 2 (ℝ × ℝ))‖ = 0
  exact norm_zero

/-- Counterexample on `outStarOpf` (`n_g = 2 = 2 n_l`) showing that pairing reactive conic
multipliers `φ_i` with `t_i ∘ outStarGenLoadEquiv` instead of `r_i` (`LiteralDualFeasible`)
admits a dual-feasible multiplier with objective `8 > 0 = reducedObj pg`, violating weak duality
even under Slater's condition. -/
theorem erratum_eqc2_tVec_fails_weak_duality :
    ∃ (fBar : BranchLimit 3) (pg qg : GenVec outStarNetwork)
      (Γ : DualMultipliers outStarNetwork),
      outStarOpf.ReducedSlater 0 fBar ∧
      outStarOpf.IsReducedOptimal 0 fBar pg qg ∧
      outStarOpf.LiteralDualFeasible outStarGenLoadEquiv Γ ∧
      outStarOpf.reducedObj pg < outStarOpf.dualObj 0 fBar Γ := by
  let fBar : BranchLimit 3 := WithLp.toLp 2 fun i ↦ if i = 2 then 1 else 10
  let pgS : GenVec outStarNetwork := WithLp.toLp 2 fun _ ↦ 1 / 2
  let qgS : GenVec outStarNetwork := WithLp.toLp 2 fun _ ↦ 11 / 2
  let pg : GenVec outStarNetwork := 0
  let qg : GenVec outStarNetwork := WithLp.toLp 2 fun _ ↦ 5
  let Γ : DualMultipliers outStarNetwork := {
    lam := 0, alphaLb := fun _ ↦ 1, alphaUb := 0
    betaLb := fun g ↦ if g.1 = 0 then 0 else 2, betaUb := 0
    theta := 0, phi := fun i ↦ if i = 2 then 2 else 0, mu := fun i ↦ if i = 2 then 2 else 0
  }
  have hfBar : fBar.ofLp 0 = 10 ∧ fBar.ofLp 1 = 10 ∧ fBar.ofLp 2 = 1 := ⟨rfl, rfl, rfl⟩
  have hS : outStarOpf.ReducedSlater 0 fBar := by
    rw [outStarOpf.reducedSlater_def]
    refine ⟨pgS, qgS, outStarOpf_linCons_strict_zero (by norm_num [pgS]) (by norm_num [pgS])
      (by norm_num [qgS]) (by norm_num [qgS]), fun g ↦ ?_, fun i ↦ ?_⟩
    · simp only [outStarOpf_pgMin, outStarOpf_pgMax, outStarOpf_qgMin, outStarOpf_qgMax, pgS, qgS]
      norm_num
    · have hev := outStar_branchFlows_zero pgS qgS
      fin_cases i
      · change ‖outStarNetwork.branchFlowVec 0 pgS qgS 0‖ < fBar.ofLp 0
        rw [hev.1]; refine (norm_pair_le_add _ _).trans_lt ?_; norm_num [pgS, qgS, hfBar.1]
      · change ‖outStarNetwork.branchFlowVec 1 pgS qgS 0‖ < fBar.ofLp 1
        rw [hev.2.1]; refine (norm_pair_le_add _ _).trans_lt ?_; norm_num [pgS, qgS, hfBar.2.1]
      · change ‖outStarNetwork.branchFlowVec 2 pgS qgS 0‖ < fBar.ofLp 2
        rw [hev.2.2, norm_zero_pair_zero, hfBar.2.2]; norm_num
  have hfeas : outStarOpf.ReducedFeasible 0 fBar pg qg := by
    rw [outStarOpf.reducedFeasible_iff]
    refine ⟨fun r ↦ (outStarOpf_linCons_strict_zero (by norm_num [pg]) (by norm_num [pg])
        (by norm_num [qg]) (by norm_num [qg]) r).le, fun g ↦ ?_, fun i ↦ ?_⟩
    · simp only [outStarOpf_pgMin, outStarOpf_pgMax, outStarOpf_qgMin, outStarOpf_qgMax,
        pg, qg, PiLp.zero_apply]
      norm_num
    · have hev := outStar_branchFlows_zero pg qg
      fin_cases i
      · change ‖outStarNetwork.branchFlowVec 0 pg qg 0‖ ≤ fBar.ofLp 0
        rw [hev.1]; norm_num [pg, qg, WithLp.norm_toLp_snd, hfBar.1]
      · change ‖outStarNetwork.branchFlowVec 1 pg qg 0‖ ≤ fBar.ofLp 1
        rw [hev.2.1]; norm_num [pg, qg, WithLp.norm_toLp_snd, hfBar.2.1]
      · change ‖outStarNetwork.branchFlowVec 2 pg qg 0‖ ≤ fBar.ofLp 2
        rw [hev.2.2, norm_zero_pair_zero, hfBar.2.2]; norm_num
  have hopt : outStarOpf.IsReducedOptimal 0 fBar pg qg := by
    rw [outStarOpf.isReducedOptimal_iff]
    refine ⟨hfeas, fun pg' qg' hfeas' ↦ ?_⟩
    have hbox := (outStarOpf.reducedFeasible_iff.mp hfeas').2.1
    rw [outStarOpf.reducedObj_def, outStarOpf.reducedObj_def, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, outStarOpf.tildeCg_apply, outStarOpf_cGen,
      outStarOpf_cSlack, sub_zero, mul_one, pg, PiLp.zero_apply]
    exact (hbox g).1.trans_eq' (outStarOpf_pgMin ▸ rfl)
  have hlit : outStarOpf.LiteralDualFeasible outStarGenLoadEquiv Γ := by
    rw [outStarOpf.literalDualFeasible_def]
    refine ⟨?_, ?_, fun i ↦ ?_, fun _ ↦ le_rfl, fun g ↦ ?_, fun i ↦ ?_⟩
    · ext g; simp [Γ, outStarOpf_cGen, outStarOpf_cSlack]
    · rw [literalReactiveStationarity_def]
      ext g
      rcases outStar_genBus_cases g with rfl | rfl
      · simp [Γ, outStarGenLoadEquiv_osg₀, outStarNetwork.tVec_apply_inl,
          show osg₀.1 = 0 from rfl]
      · have hfl : outStarNetwork.flowMatrix 2 osl₀.1 = -1 := by
          have hl : osl₀.1 = 2 := rfl
          rw [hl, outStar_flowMatrix_apply]; simp
        simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_zero, Γ, zero_add,
          Fin.sum_univ_three, Fin.isValue, outStarGenLoadEquiv_osg₁, outStarNetwork.tVec_apply_inr,
          hfl, Pi.smul_apply, smul_eq_mul]
        have h01 : osg₁.1 = 1 := rfl
        norm_num [h01]
    · fin_cases i <;> simp [Γ, WithLp.norm_toLp_snd]
    · rcases outStar_genBus_cases g with rfl | rfl
      · simp [Γ, show (osg₀.1 = 0) from rfl]
      · simp only [Γ, show osg₁.1 = 1 from rfl]; norm_num
    · fin_cases i <;> simp [Γ]
  have hgap : outStarOpf.reducedObj pg < outStarOpf.dualObj 0 fBar Γ := by
    have hprim : outStarOpf.reducedObj pg = 0 := by simp [outStarOpf.reducedObj_def, pg]
    have hdual : outStarOpf.dualObj 0 fBar Γ = 8 := by
      rw [outStarOpf.dualObj_def]
      simp only [Γ, dotProduct, outStar_sum_gen, Fin.sum_univ_three, outStarOpf_pgMin,
        outStarOpf_qgMin, mul_zero, add_zero, hfBar.2.2, show osg₀.1 = 0 from rfl,
        show osg₁.1 = 1 from rfl]
      norm_num
    linarith
  exact ⟨fBar, pg, qg, Γ, hS, hopt, hlit, hgap⟩

/-! ### 2. Load-demand index range `i ∈ [n]` in Theorem 1 (`\label{prop:1}`, line 394) -/

private def c4g₀ : GenBus case4baNetwork := ⟨0, by rw [case4baNetwork_isGen]; rfl⟩

/-- Whenever a radial network `N : RadialNetwork n` contains at least one generator bus, the number
of load buses `n_l` is strictly less than `n`, and `n_l + n` strictly exceeds the dimension `2 n_l`
of `LoadDemand N`. -/
theorem erratum_load_index_lt_n {n : ℕ} (N : RadialNetwork n) (hgen : Nonempty (GenBus N)) :
    Fintype.card (LoadBus N) < n ∧
      Fintype.card (LoadBus N ⊕ LoadBus N) < Fintype.card (LoadBus N) + n := by
  let e : Fin n ≃ GenBus N ⊕ LoadBus N :=
    { toFun := fun i ↦
        if h : N.isGen i = true then .inl ⟨i, h⟩
        else .inr ⟨i, Bool.eq_false_iff.mpr h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun i ↦ by by_cases h : N.isGen i = true <;> simp [h]
      right_inv := fun u ↦ by
        rcases u with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [hi] }
  have hsum : Fintype.card (GenBus N) + Fintype.card (LoadBus N) = n := by
    rw [← Fintype.card_sum, ← Fintype.card_congr e, Fintype.card_fin]
  have hpos : 0 < Fintype.card (GenBus N) := Fintype.card_pos
  have h2l : Fintype.card (LoadBus N ⊕ LoadBus N) =
      Fintype.card (LoadBus N) + Fintype.card (LoadBus N) := Fintype.card_sum ..
  omega

/-- Concrete out-of-bounds witness on `case4baNetwork`: `n_l = 2 < 3 = n` and `2 n_l = 4 < 2 + 3`,
so indices `i = 3` and `n_l + 3 = 5` in `for all i ∈ [n]` fall outside `LoadDemand case4baNetwork`.
-/
theorem erratum_case4ba_load_index_out_of_bounds :
    Fintype.card (LoadBus case4baNetwork) = 2 ∧
      Fintype.card (LoadBus case4baNetwork ⊕ LoadBus case4baNetwork) = 4 ∧
      Fintype.card (LoadBus case4baNetwork) < 3 ∧
      Fintype.card (LoadBus case4baNetwork ⊕ LoadBus case4baNetwork) <
        Fintype.card (LoadBus case4baNetwork) + 3 :=
  ⟨case4ba_card_load, by rw [Fintype.card_sum, case4ba_card_load],
    erratum_load_index_lt_n case4baNetwork ⟨c4g₀⟩⟩

end Papers.arxiv_2305_00400
