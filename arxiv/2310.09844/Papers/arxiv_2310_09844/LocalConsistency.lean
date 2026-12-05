module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, Miguel A. Lejeune,
   "Risk-Adaptive Local Decision Rules", arXiv:2310.09844, https://arxiv.org/abs/2310.09844.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09844.Defs
public import Papers.arxiv_2310_09844.TrainingProblems
public import Papers.arxiv_2310_09844.RiskMeasures
public import TauCeti.Topology.Semicontinuity.GammaConvergence
public import PaperLib.Optimization.VariationalStability.EpiTightness

/-!
# Local Consistency of Risk-Adaptive Decision Rules

Formalizes Section 3 (*Local Consistency*) and Supplementary Material proofs for *Risk-Adaptive
Local Decision Rules* (`arXiv:2310.09844`, Royset and Lejeune,
`RoysetLejeune_decisionrules_revision2a.tex`, submitted 2023-10-15) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_09844.tendsto_eval_of_tendsto`,
  `Papers.arxiv_2310_09844.tendsto_add_const_continuousMap`,
  `Papers.arxiv_2310_09844.mem_marginSet_of_tendsto`: uniform evaluation and margin closedness.
- `Papers.arxiv_2310_09844.tpLimitPhi`, `Papers.arxiv_2310_09844.liminf_le_tpContPhi`,
  `Papers.arxiv_2310_09844.tendstoGamma_tpContPhi`: limit functional `φ` and epi-convergence.
- `Papers.arxiv_2310_09844.thm_convergence`,
  `Papers.arxiv_2310_09844.thm_convergence_const_reg`: `\label{thm:convergence}` and
  constant-rule regularization under repaired `h (0, 0) = 0`.
- `Papers.arxiv_2310_09844.cor_convergenceNoIneq`: repaired `\label{cor:convergenceNoIneq}`
  supplying the `C`-interiority condition of `(e)` for `q = 0`.
- `Papers.arxiv_2310_09844.cor_convergence`: limiting bound.

## Formalization Notes

- `\label{thm:convergence}` (lines 303, 1273-1277) concludes `h(F^\star, G^\star) = 0` without
  `h(0, 0) = 0`; `thm_convergence_const_reg` supplies `h (0, 0) = 0`.
- `\label{cor:convergenceNoIneq}` (lines 327-348) omits the `C`-interiority condition of `(e)` for
  `q = 0`; `cor_convergenceNoIneq` supplies this hypothesis directly.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2310_09844

section TopologicalHelpers

lemma tendsto_eval_of_tendsto {r d : ℕ} {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    (hΞ : IsCompact Ξ) {ι : Type*} {l : Filter ι}
    {Fseq : ι → C(↥Ξ, EuclideanSpace ℝ (Fin d))} {F : C(↥Ξ, EuclideanSpace ℝ (Fin d))}
    {ξseq : ι → ↥Ξ} {ξbar : ↥Ξ} (hF : Tendsto Fseq l (𝓝 F)) (hξ : Tendsto ξseq l (𝓝 ξbar)) :
    Tendsto (fun k ↦ Fseq k (ξseq k)) l (𝓝 (F ξbar)) := by
  let _ := isCompact_iff_compactSpace.mp hΞ
  exact (continuous_eval.tendsto (F, ξbar)).comp (hF.prodMk_nhds hξ)

lemma tendsto_add_const_continuousMap {r d : ℕ} {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    {ι : Type*} {l : Filter ι} (F : C(↥Ξ, EuclideanSpace ℝ (Fin d)))
    {xseq : ι → EuclideanSpace ℝ (Fin d)} (hx : Tendsto xseq l (𝓝 0)) :
    Tendsto (fun μ ↦ F + ContinuousMap.const ↥Ξ (xseq μ)) l (𝓝 F) := by
  have hconst : Tendsto (fun μ ↦ ContinuousMap.const ↥Ξ (xseq μ)) l (𝓝 0) :=
    (ContinuousMap.continuous_const'.tendsto 0).comp hx
  simpa only [add_zero] using (tendsto_const_nhds (x := F)).add hconst

private lemma eventually_of_frequently_pair_or {α : Type*} {l : Filter α} [l.NeBot]
    {P Q : α → Prop} (h : ∀ᶠ a in l, P a ∨ Q a) : (∃ᶠ a in l, P a) ∨ (∃ᶠ a in l, Q a) := by
  by_cases hP : ∃ᶠ a in l, P a; · exact Or.inl hP
  exact Or.inr ((h.and (not_frequently.mp hP)).mono
    (fun _ ⟨hPQ, hnP⟩ ↦ hPQ.resolve_left hnP) |>.frequently)

lemma mem_marginSet_of_tendsto {r m : ℕ} {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    (hΞ : IsCompact Ξ) {ε : ℝ} {δ : EReal} {δseq : ℕ → EReal}
    {Gseq : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin m))} {G : C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    {ξseq : ℕ → ↥Ξ} {ξbar : ↥Ξ} (hG : Tendsto Gseq atTop (𝓝 G))
    (hξ : Tendsto ξseq atTop (𝓝 ξbar)) (hδ : Tendsto δseq atTop (𝓝 δ))
    (hmem : ∀ᶠ ν in atTop, Gseq ν (ξseq ν) ∈ marginSet m ε (δseq ν)) :
    G ξbar ∈ marginSet m ε δ := by
  have hv i : Tendsto (fun ν ↦ (Gseq ν (ξseq ν) i : EReal)) atTop (𝓝 (G ξbar i : EReal)) :=
    (continuous_coe_real_ereal.comp (EuclideanSpace.proj i).continuous).tendsto _ |>.comp
      (tendsto_eval_of_tendsto hΞ hG hξ)
  refine mem_marginSet_iff.mpr fun i ↦ ?_
  rcases eventually_of_frequently_pair_or (hmem.mono fun ν hν ↦ (mem_marginSet_iff.mp hν) i)
      with hL | hR
  · obtain ⟨φ, hφ, hL⟩ := extraction_of_frequently_atTop hL
    exact Or.inl ⟨le_of_tendsto_of_tendsto (hδ.neg.comp hφ.tendsto_atTop)
        ((hv i).comp hφ.tendsto_atTop) (Eventually.of_forall fun j ↦ (hL j).1),
      le_of_tendsto_of_tendsto ((hv i).comp hφ.tendsto_atTop) tendsto_const_nhds
        (Eventually.of_forall fun j ↦ (hL j).2)⟩
  · obtain ⟨φ, hφ, hR⟩ := extraction_of_frequently_atTop hR
    exact Or.inr ⟨le_of_tendsto_of_tendsto tendsto_const_nhds ((hv i).comp hφ.tendsto_atTop)
        (Eventually.of_forall fun j ↦ (hR j).1),
      le_of_tendsto_of_tendsto ((hv i).comp hφ.tendsto_atTop) (hδ.comp hφ.tendsto_atTop)
        (Eventually.of_forall fun j ↦ (hR j).2)⟩

end TopologicalHelpers

section LimitPhi

variable {Ω : Type*} {r n m q : ℕ} {Ξ : Set (EuclideanSpace ℝ (Fin r))}
  {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
  {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n))} {Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m))}
  {h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ}
  {ξbar : ↥Ξ} {ε : ℝ} {δ : EReal}

/-- Limit extended-real objective functional `φ(F, G)` at `ξbar` matching `(AP)(ξbar)` plus `h`
and the margin constraint `G ξbar ∈ D_ε(δ)`. -/
def tpLimitPhi (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n))) (Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m)))
    (h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ)
    (ξbar : ↥Ξ) (ε : ℝ) (δ : EReal)
    (FG : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m))) : EReal := by
  classical
  exact if FG.1 ∈ Fset ∧ FG.2 ∈ Gset ∧
      IsActualFeasible C ψ (ξbar : EuclideanSpace ℝ (Fin r)) (FG.1 ξbar)
        (heaviside (FG.2 ξbar)) ∧ FG.2 ξbar ∈ marginSet m ε δ
    then ((ψ₀ ((ξbar : EuclideanSpace ℝ (Fin r)), FG.1 ξbar, heaviside (FG.2 ξbar)) +
      h FG : ℝ) : EReal)
    else ⊤

lemma tpLimitPhi_of_feasible
    {FG : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    (hF : FG.1 ∈ Fset) (hG : FG.2 ∈ Gset)
    (hact : IsActualFeasible C ψ (ξbar : EuclideanSpace ℝ (Fin r)) (FG.1 ξbar)
      (heaviside (FG.2 ξbar))) (hmarg : FG.2 ξbar ∈ marginSet m ε δ) :
    tpLimitPhi C ψ₀ ψ Fset Gset h ξbar ε δ FG =
      ((ψ₀ ((ξbar : EuclideanSpace ℝ (Fin r)), FG.1 ξbar, heaviside (FG.2 ξbar)) +
        h FG : ℝ) : EReal) := by
  simp only [tpLimitPhi, hF, hG, hact, hmarg, and_self, ↓reduceIte]

lemma tpLimitPhi_of_not_feasible
    {FG : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    (hn : ¬ (FG.1 ∈ Fset ∧ FG.2 ∈ Gset ∧
      IsActualFeasible C ψ (ξbar : EuclideanSpace ℝ (Fin r)) (FG.1 ξbar)
        (heaviside (FG.2 ξbar)) ∧ FG.2 ξbar ∈ marginSet m ε δ)) :
    tpLimitPhi C ψ₀ ψ Fset Gset h ξbar ε δ FG = ⊤ := by
  simp only [tpLimitPhi, hn, ↓reduceIte]

lemma tpLimitPhi_lt_top_iff
    {FG : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m))} :
    tpLimitPhi C ψ₀ ψ Fset Gset h ξbar ε δ FG < ⊤ ↔
      FG.1 ∈ Fset ∧ FG.2 ∈ Gset ∧ IsActualFeasible C ψ (ξbar : EuclideanSpace ℝ (Fin r))
        (FG.1 ξbar) (heaviside (FG.2 ξbar)) ∧ FG.2 ξbar ∈ marginSet m ε δ := by
  by_cases hc : FG.1 ∈ Fset ∧ FG.2 ∈ Gset ∧ IsActualFeasible C ψ
      (ξbar : EuclideanSpace ℝ (Fin r)) (FG.1 ξbar) (heaviside (FG.2 ξbar)) ∧
      FG.2 ξbar ∈ marginSet m ε δ
  · rw [tpLimitPhi_of_feasible hc.1 hc.2.1 hc.2.2.1 hc.2.2.2]
    exact iff_of_true (EReal.coe_lt_top _) hc
  · rw [tpLimitPhi_of_not_feasible hc]; exact iff_of_false (lt_irrefl ⊤) hc

/-- Under risk constancy and `[Nonempty Ω]`, `tpContPhi` at `fun _ ↦ ξbar` equals `tpLimitPhi`. -/
lemma tpContPhi_const_eq_tpLimitPhi [Nonempty Ω] {R₀ : (Ω → ℝ) → ℝ} {R : Fin q → (Ω → ℝ) → ℝ}
    (hR₀ : IsRealRiskConstancy R₀) (hR : ∀ k, IsRealRiskConstancy (R k))
    (FG : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m))) :
    tpContPhi C ψ₀ ψ R₀ R Fset Gset h (fun _ : Ω ↦ ξbar) ε δ FG =
      tpLimitPhi C ψ₀ ψ Fset Gset h ξbar ε δ FG := by
  have hfeas_iff : IsTpContFeasible C ψ R Fset Gset (fun _ : Ω ↦ ξbar) ε δ FG.1 FG.2 ↔
      FG.1 ∈ Fset ∧ FG.2 ∈ Gset ∧ IsActualFeasible C ψ (ξbar : EuclideanSpace ℝ (Fin r))
        (FG.1 ξbar) (heaviside (FG.2 ξbar)) ∧ FG.2 ξbar ∈ marginSet m ε δ := by
    rw [isTpContFeasible_iff, isActualFeasible_iff]
    simp only [isRealRiskConstancy_iff.mp (hR _) _, forall_const]; tauto
  by_cases hf : IsTpContFeasible C ψ R Fset Gset (fun _ : Ω ↦ ξbar) ε δ FG.1 FG.2
  · have hfg := hfeas_iff.mp hf
    rw [tpContPhi_of_feasible hf, tpContObj_apply, isRealRiskConstancy_iff.mp hR₀ _,
      tpLimitPhi_of_feasible hfg.1 hfg.2.1 hfg.2.2.1 hfg.2.2.2]
  · rw [tpContPhi_of_not_feasible hf, tpLimitPhi_of_not_feasible (mt hfeas_iff.mpr hf)]

end LimitPhi

section ExtendAndPsiHelpers

private lemma tendsto_extend_of_strictMono {α : Type*} [TopologicalSpace α]
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ℕ → α} {a : α} (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (Function.extend φ u fun _ ↦ a) atTop (𝓝 a) :=
  tendsto_def.mpr fun U hU ↦ by
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hu.eventually_mem hU)
    filter_upwards [eventually_ge_atTop (φ J)] with ν hν
    by_cases hn : ∃ j, φ j = ν
    · obtain ⟨j, rfl⟩ := hn
      rw [mem_preimage, hφ.injective.extend_apply]; exact hJ j (hφ.le_iff_le.mp hν)
    · rw [mem_preimage, Function.extend_apply' _ _ _ hn]; exact mem_of_mem_nhds hU

private lemma extend_mem_of_strictMono {α : Type*} {S : Set α}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ℕ → α} {a : α} (ha : a ∈ S) (hu : ∀ j, u j ∈ S) :
    ∀ ν, Function.extend φ u (fun _ ↦ a) ν ∈ S := fun ν ↦ by
  by_cases hn : ∃ j, φ j = ν
  · obtain ⟨j, rfl⟩ := hn; rw [hφ.injective.extend_apply]; exact hu j
  · rw [Function.extend_apply' _ _ _ hn]; exact ha

section CompHelpers

variable {r n m : ℕ} {Ξ : Set (EuclideanSpace ℝ (Fin r))}
  {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
  {ψk : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {ψkν : ℕ → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) → ℝ}
  (hlim : ∀ (ξ' : ↥Ξ) x y, (x, y) ∈ C → ∀ ξs xs, (∀ ν, (xs ν, y) ∈ C) →
    Tendsto ξs atTop (𝓝 ξ') → Tendsto xs atTop (𝓝 x) →
    Tendsto (fun ν ↦ ψkν ν ((ξs ν : EuclideanSpace ℝ (Fin r)), xs ν, y))
      atTop (𝓝 (ψk ((ξ' : EuclideanSpace ℝ (Fin r)), x, y))))
include hlim

private lemma tendsto_comp_of_eventually_mem_C
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ξ' : ↥Ξ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} (hxC : (x, y) ∈ C)
    {ξs : ℕ → ↥Ξ} {xs : ℕ → EuclideanSpace ℝ (Fin n)} (hxsC : ∀ᶠ j in atTop, (xs j, y) ∈ C)
    (hξs : Tendsto ξs atTop (𝓝 ξ')) (hxs : Tendsto xs atTop (𝓝 x)) :
    Tendsto (fun j ↦ ψkν (φ j) ((ξs j : EuclideanSpace ℝ (Fin r)), xs j, y))
      atTop (𝓝 (ψk ((ξ' : EuclideanSpace ℝ (Fin r)), x, y))) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hxsC
  let xs0 j := if j < N then x else xs j
  have hmem' : ∀ ν, (Function.extend φ xs0 (fun _ ↦ x) ν, y) ∈ C :=
    extend_mem_of_strictMono (S := {z | (z, y) ∈ C}) hφ hxC fun j ↦ by
      dsimp only [xs0]; split_ifs with hj; exacts [hxC, hN j (not_lt.mp hj)]
  have heq j (hj : N ≤ j) : xs0 j = xs j := by simp only [xs0, not_lt_of_ge hj, ↓reduceIte]
  refine ((hlim ξ' x y hxC _ _ hmem' (tendsto_extend_of_strictMono hφ hξs)
    (tendsto_extend_of_strictMono hφ
      (hxs.congr' (eventually_atTop.mpr ⟨N, fun j hj ↦ (heq j hj).symm⟩)))).comp
      hφ.tendsto_atTop).congr' (eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩)
  dsimp only [Function.comp_apply]
  rw [hφ.injective.extend_apply, hφ.injective.extend_apply, heq j hj]

private lemma tendsto_risk_comp_of_eventually_mem_C {Ω : Type*} {Rk : (Ω → ℝ) → ℝ}
    (hR_const : IsRealRiskConstancy Rk) (hR_cont : Continuous Rk)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ξbar : ↥Ξ} {ξs : ℕ → Ω → ↥Ξ}
    {Gs : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {xbar : EuclideanSpace ℝ (Fin n)} {ybar : EuclideanSpace ℝ (Fin m)}
    {Fseq : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hC_mem : (xbar, ybar) ∈ C)
    (hev_C : ∀ ω, ∀ᶠ j in atTop, (Fseq j ω, ybar) ∈ C)
    (hξ : ∀ ω, Tendsto (fun j ↦ ξs j ω) atTop (𝓝 ξbar))
    (hF : ∀ ω, Tendsto (fun j ↦ Fseq j ω) atTop (𝓝 xbar))
    (hev_heav : ∀ᶠ j in atTop, ∀ ω, heaviside (Gs j ω) = ybar) :
    Tendsto (fun j ↦ Rk fun ω ↦ ψkν (φ j)
        ((ξs j ω : EuclideanSpace ℝ (Fin r)), Fseq j ω, heaviside (Gs j ω)))
      atTop (𝓝 (ψk ((ξbar : EuclideanSpace ℝ (Fin r)), xbar, ybar))) :=
  (show Tendsto (fun j ↦ Rk fun ω ↦ ψkν (φ j)
      ((ξs j ω : EuclideanSpace ℝ (Fin r)), Fseq j ω, ybar))
    atTop (𝓝 (ψk ((ξbar : EuclideanSpace ℝ (Fin r)), xbar, ybar))) by
      simpa only [Function.comp_def, isRealRiskConstancy_iff.mp hR_const _] using
        hR_cont.tendsto _ |>.comp (tendsto_pi_nhds.mpr fun ω ↦
          tendsto_comp_of_eventually_mem_C hlim hφ hC_mem (hev_C ω) (hξ ω) (hF ω))).congr'
    (hev_heav.mono fun j hj ↦ by simp only [hj _])

end CompHelpers

private lemma tendsto_finset_sup'_max_zero {Ω : Type*} [Fintype Ω] [Nonempty Ω] {u : ℕ → Ω → ℝ}
    (hu : ∀ ω, Tendsto (fun ν ↦ u ν ω) atTop (𝓝 0)) :
    Tendsto (fun ν ↦ Finset.univ.sup' Finset.univ_nonempty fun ω ↦ max 0 (u ν ω))
      atTop (𝓝 0) :=
  tendsto_order.mpr
    ⟨fun _ ha ↦ Eventually.of_forall fun ν ↦ ha.trans_le ((le_max_left 0 _).trans
      (Finset.le_sup' (fun ω ↦ max 0 (u ν ω)) (Finset.mem_univ (Classical.arbitrary Ω)))),
    fun _ hb ↦ (eventually_all.mpr fun ω ↦ (hu ω).eventually (Iio_mem_nhds hb)).mono fun _ hν ↦
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun ω _ ↦ max_lt hb (hν ω)⟩

private lemma exists_shift_pos {Ω : Type*} [Finite Ω] [Nonempty Ω] {ε : ℝ} {δ : EReal}
    {δν : ℕ → EReal} (hδ : (ε : EReal) < δ) (hδν : Tendsto δν atTop (𝓝 δ))
    {gbar : ℝ} {gν : ℕ → Ω → ℝ} (hg : ∀ ω, Tendsto (fun ν ↦ gν ν ω) atTop (𝓝 gbar))
    (hmem : (gbar : EReal) ∈ Set.Icc (ε : EReal) δ) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ ω, ∀ᶠ ν in atTop, ((gν ν ω + b ν : ℝ) : EReal) ∈ Set.Icc (ε : EReal) (δν ν) := by
  let _ := Fintype.ofFinite Ω
  have hδ_bot : δ ≠ ⊥ := (bot_le.trans_lt hδ).ne'
  have hle_sup (f : Ω → ℝ) ω : f ω ≤ Finset.univ.sup' Finset.univ_nonempty fun ω' ↦ max 0 (f ω') :=
    (le_max_right 0 _).trans (Finset.le_sup' (fun ω' ↦ max 0 (f ω')) (Finset.mem_univ ω))
  by_cases h1 : (gbar : EReal) = (ε : EReal)
  · let b ν := Finset.univ.sup' Finset.univ_nonempty fun ω ↦ max 0 (ε - gν ν ω)
    have hb := tendsto_finset_sup'_max_zero fun ω ↦ by
      simpa only [EReal.coe_eq_coe_iff.mp h1, sub_self] using
        (tendsto_const_nhds (x := ε)).sub (hg ω)
    refine ⟨b, hb, fun ω ↦ ?_⟩
    filter_upwards [(continuous_coe_real_ereal.tendsto _ |>.comp
        (by simpa only [add_zero] using (hg ω).add hb)).eventually_lt hδν (h1 ▸ hδ)] with ν hub
    exact ⟨by exact_mod_cast (by linarith [hle_sup (fun ω' ↦ ε - gν ν ω') ω] : ε ≤ gν ν ω + b ν),
      hub.le⟩
  · by_cases h2 : (gbar : EReal) = δ
    · have hδ_top : δ ≠ ⊤ := fun ht ↦ by rw [ht] at h2; exact EReal.coe_ne_top _ h2
      let b ν := -(Finset.univ.sup' Finset.univ_nonempty fun ω ↦ max 0 (gν ν ω - (δν ν).toReal))
      have hb : Tendsto b atTop (𝓝 0) := by
        simpa only [neg_zero] using (tendsto_finset_sup'_max_zero fun ω ↦ by
          simpa only [Function.comp_def, EReal.coe_eq_coe_iff.mp
            ((EReal.coe_toReal hδ_top hδ_bot).trans h2.symm), sub_self] using
            (hg ω).sub ((EReal.tendsto_toReal hδ_top hδ_bot).comp hδν)).neg
      refine ⟨b, hb, fun ω ↦ ?_⟩
      filter_upwards [hδν.eventually_lt tendsto_const_nhds (lt_top_iff_ne_top.mpr hδ_top),
        tendsto_const_nhds.eventually_lt hδν hδ,
        tendsto_const_nhds.eventually_lt (by simpa only [add_zero] using (hg ω).add hb)
          (by exact_mod_cast (h2 ▸ hδ))] with ν hntop hnbot hge
      have hle := hle_sup (fun ω' ↦ gν ν ω' - (δν ν).toReal) ω
      exact ⟨by exact_mod_cast hge.le, (EReal.coe_le_coe_iff.mpr (by linarith)).trans_eq
        (EReal.coe_toReal hntop.ne (bot_le.trans_lt hnbot).ne')⟩
    · refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun ω ↦ ?_⟩
      have hsum : Tendsto (fun ν ↦ ((gν ν ω + 0 : ℝ) : EReal)) atTop (𝓝 (gbar : EReal)) :=
        continuous_coe_real_ereal.tendsto _ |>.comp (by simpa only [add_zero] using hg ω)
      exact ((tendsto_const_nhds.eventually_lt hsum (lt_of_le_of_ne hmem.1 (Ne.symm h1))).and
        (hsum.eventually_lt hδν (lt_of_le_of_ne hmem.2 h2))).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩

private lemma exists_recovery_G {Ω : Type*} [Finite Ω] [Nonempty Ω] {r m : ℕ}
    {Ξ : Set (EuclideanSpace ℝ (Fin r))} {Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    {ξbar : ↥Ξ} {ξν : ℕ → Ω → ↥Ξ} {ε : ℝ} {δ : EReal} {δν : ℕ → EReal}
    (hδ : (ε : EReal) < δ) (hδν : Tendsto δν atTop (𝓝 δ))
    (hξν : ∀ ω, Tendsto (fun ν ↦ ξν ν ω) atTop (𝓝 ξbar))
    (hG_shift : ∀ G ∈ Gset, ∀ b, G + ContinuousMap.const ↥Ξ b ∈ Gset)
    {G : C(↥Ξ, EuclideanSpace ℝ (Fin m))} (hG : G ∈ Gset) (hG_marg : G ξbar ∈ marginSet m ε δ) :
    ∃ Gseq : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin m)),
      (∀ ν, Gseq ν ∈ Gset) ∧ Tendsto Gseq atTop (𝓝 G) ∧
      (∀ᶠ ν in atTop, ∀ ω, Gseq ν (ξν ν ω) ∈ marginSet m ε (δν ν)) := by
  classical
  have hcoord : ∀ i : Fin m, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ ω, ∀ᶠ ν in atTop,
      ((G (ξν ν ω) i + b ν : ℝ) : EReal) ∈ Set.Icc (-δν ν) (-(ε : EReal)) ∨
        ((G (ξν ν ω) i + b ν : ℝ) : EReal) ∈ Set.Icc (ε : EReal) (δν ν) := fun i ↦ by
    have hg (ω : Ω) : Tendsto (fun ν ↦ G (ξν ν ω) i) atTop (𝓝 (G ξbar i)) :=
      ((EuclideanSpace.proj i).continuous.comp G.continuous).tendsto _ |>.comp (hξν ω)
    rcases (mem_marginSet_iff.mp hG_marg) i with hL | hR
    · obtain ⟨b, hb, hm⟩ := exists_shift_pos hδ hδν (fun ω ↦ (hg ω).neg)
        ⟨by simpa only [EReal.coe_neg, neg_neg] using EReal.neg_le_neg_iff.mpr hL.2,
         by simpa only [EReal.coe_neg, neg_neg] using EReal.neg_le_neg_iff.mpr hL.1⟩
      refine ⟨fun ν ↦ -b ν, by simpa only [neg_zero] using hb.neg,
        fun ω ↦ (hm ω).mono fun ν hν ↦ Or.inl ?_⟩
      have hν' : -((G (ξν ν ω) i + -b ν : ℝ) : EReal) ∈ Set.Icc (ε : EReal) (δν ν) := by
        simpa only [Pi.neg_apply, ← EReal.coe_neg, neg_add, neg_neg] using hν
      exact ⟨by simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr hν'.2,
        by simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr hν'.1⟩
    · obtain ⟨b, hb, hm⟩ := exists_shift_pos hδ hδν hg hR
      exact ⟨b, hb, fun ω ↦ (hm ω).mono fun ν hν ↦ Or.inr hν⟩
  choose bcoord hb_tend hb_mem using hcoord
  refine ⟨fun ν ↦ G + ContinuousMap.const ↥Ξ (WithLp.toLp 2 fun i ↦ bcoord i ν),
    fun ν ↦ hG_shift G hG _, tendsto_add_const_continuousMap G <|
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).tendsto 0 |>.comp (tendsto_pi_nhds.mpr hb_tend),
    eventually_all.mpr fun ω ↦ (eventually_all.mpr fun i ↦ hb_mem i ω).mono fun ν hν ↦
      mem_marginSet_iff.mpr fun i ↦ by
        simpa only [ContinuousMap.add_apply, ContinuousMap.const_apply, PiLp.add_apply] using hν i⟩

end ExtendAndPsiHelpers

section LiminfAndMain

variable {Ω : Type*} {r n m q : ℕ} {Ξ : Set (EuclideanSpace ℝ (Fin r))}
  {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
  {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {ψ₀ν : ℕ → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {ψν : ℕ → Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) → ℝ}
  {R₀ : (Ω → ℝ) → ℝ} {R : Fin q → (Ω → ℝ) → ℝ}
  {Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n))} {Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m))}
  {h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ}
  {hν : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ}
  {ξbar : ↥Ξ} {ξν : ℕ → Ω → ↥Ξ} {ε : ℝ} {δ : EReal} {δν : ℕ → EReal}

private lemma tpContPhi_iInf_subtype (ν : ℕ) :
    (⨅ FG : ↥(Fset ×ˢ Gset), tpContPhi C (ψ₀ν ν) (ψν ν) R₀ R Fset Gset (hν ν)
        (ξν ν) ε (δν ν) FG.1) =
      tpContMinVal C (ψ₀ν ν) (ψν ν) R₀ R Fset Gset (hν ν) (ξν ν) ε (δν ν) := by
  classical
  rw [tpContMinVal_def]
  refine le_antisymm (le_iInf fun FG ↦ ?_) (le_iInf fun FG ↦ iInf_le _ FG.1)
  by_cases hmem : FG ∈ Fset ×ˢ Gset
  · exact iInf_le (fun _ : ↥(Fset ×ˢ Gset) ↦ _) ⟨FG, hmem⟩
  · rw [tpContPhi_of_not_feasible fun hf ↦
      hmem ⟨(isTpContFeasible_iff.mp hf).1, (isTpContFeasible_iff.mp hf).2.1⟩]; exact le_top

section SharedLiminfHyp

variable [Finite Ω] [Nonempty Ω] (hΞ : IsCompact Ξ) (hC : IsClosed C)
  (hR₀_const : IsRealRiskConstancy R₀) (hR₀_cont : Continuous R₀)
  (hR_const : ∀ k, IsRealRiskConstancy (R k)) (hR_cont : ∀ k, Continuous (R k))
  (hε : 0 < ε) (hδν : Tendsto δν atTop (𝓝 δ)) (hξν : ∀ ω, Tendsto (fun ν ↦ ξν ν ω) atTop (𝓝 ξbar))
  (hψ₀_lim : ∀ (ξ' : ↥Ξ) x y, (x, y) ∈ C → ∀ ξs xs, (∀ ν, (xs ν, y) ∈ C) →
    Tendsto ξs atTop (𝓝 ξ') → Tendsto xs atTop (𝓝 x) →
    Tendsto (fun ν ↦ ψ₀ν ν ((ξs ν : EuclideanSpace ℝ (Fin r)), xs ν, y))
      atTop (𝓝 (ψ₀ ((ξ' : EuclideanSpace ℝ (Fin r)), x, y))))
  (hψ_lim : ∀ k : Fin q, ∀ (ξ' : ↥Ξ) x y, (x, y) ∈ C → ∀ ξs xs, (∀ ν, (xs ν, y) ∈ C) →
    Tendsto ξs atTop (𝓝 ξ') → Tendsto xs atTop (𝓝 x) →
    Tendsto (fun ν ↦ ψν ν k ((ξs ν : EuclideanSpace ℝ (Fin r)), xs ν, y))
      atTop (𝓝 (ψ k ((ξ' : EuclideanSpace ℝ (Fin r)), x, y))))
include hΞ hC hR₀_const hR₀_cont hR_const hR_cont hε hδν hξν hψ₀_lim hψ_lim

section LiminfOnly

variable (hh_liminf : ∀ {F' G' Fseq' Gseq'}, F' ∈ Fset → G' ∈ Gset →
  (∀ ν, Fseq' ν ∈ Fset) → (∀ ν, Gseq' ν ∈ Gset) →
  Tendsto Fseq' atTop (𝓝 F') → Tendsto Gseq' atTop (𝓝 G') →
  (h (F', G') : EReal) ≤ liminf (fun ν ↦ (hν ν (Fseq' ν, Gseq' ν) : EReal)) atTop)
include hh_liminf

private lemma liminf_le_tpLimitPhi {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {Fseq : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin n))} {Gseq : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    {F : C(↥Ξ, EuclideanSpace ℝ (Fin n))} {G : C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    (hF : F ∈ Fset) (hG : G ∈ Gset)
    (hFseq : Tendsto Fseq atTop (𝓝 F)) (hGseq : Tendsto Gseq atTop (𝓝 G)) :
    tpLimitPhi C ψ₀ ψ Fset Gset h ξbar ε δ (F, G) ≤
      liminf (fun j ↦ tpContPhi C (ψ₀ν (φ j)) (ψν (φ j)) R₀ R Fset Gset (hν (φ j))
        (ξν (φ j)) ε (δν (φ j)) (Fseq j, Gseq j)) atTop := by
  classical
  by_contra! hlt
  obtain ⟨c, hlim_lt_c, hc_lt_phi⟩ := exists_between hlt
  obtain ⟨ψ₁, hψ₁, hψ₁c⟩ :=
    extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hlim_lt_c)
  obtain ⟨ψ₂, hψ₂, hσ⟩ := strictMono_subseq_of_tendsto_atTop (hφ.comp hψ₁.tendsto_atTop)
  let τ := ψ₁ ∘ ψ₂; let σ := (φ ∘ ψ₁) ∘ ψ₂; let ω₀ := Classical.arbitrary Ω
  have hτ := hψ₁.tendsto_atTop.comp hψ₂.tendsto_atTop
  have hF_sub := hFseq.comp hτ; have hG_sub := hGseq.comp hτ
  have hξ_sub ω := (hξν ω).comp hσ.tendsto_atTop
  have hF_eval ω := tendsto_eval_of_tendsto hΞ hF_sub (hξ_sub ω)
  have hσ_feas : ∀ j, IsTpContFeasible C (ψν (σ j)) R Fset Gset (ξν (σ j)) ε (δν (σ j))
      (Fseq (τ j)) (Gseq (τ j)) := fun j ↦
    tpContPhi_lt_top_iff.mp ((hψ₁c (ψ₂ j)).trans (hc_lt_phi.trans_le le_top))
  have hG_marg := mem_marginSet_of_tendsto hΞ hG_sub (hξ_sub ω₀) (hδν.comp hσ.tendsto_atTop)
    (Eventually.of_forall fun j ↦ (isTpContFeasible_iff.mp (hσ_feas j)).2.2.2.2 _)
  have hev_heav := eventually_all.mpr fun ω ↦ eventually_heaviside_eq_of_tendsto_marginSet hε
    hG_marg (tendsto_eval_of_tendsto hΞ hG_sub (hξ_sub ω))
  have hev_C (ω : Ω) : ∀ᶠ j in atTop, (Fseq (τ j) (ξν (σ j) ω), heaviside (G ξbar)) ∈ C :=
    hev_heav.mono fun j hj ↦ by rw [← hj ω]; exact (isTpContFeasible_iff.mp (hσ_feas j)).2.2.2.1 ω
  have hFG_C : (F ξbar, heaviside (G ξbar)) ∈ C :=
    hC.mem_of_tendsto ((hF_eval ω₀).prodMk_nhds tendsto_const_nhds) (hev_C ω₀)
  have hψk_le : ∀ k : Fin q,
      ψ k ((ξbar : EuclideanSpace ℝ (Fin r)), F ξbar, heaviside (G ξbar)) ≤ 0 := fun k ↦
    le_of_tendsto (tendsto_risk_comp_of_eventually_mem_C (hψ_lim k) (hR_const k) (hR_cont k) hσ
      hFG_C hev_C hξ_sub hF_eval hev_heav)
      (Eventually.of_forall fun j ↦ (isTpContFeasible_iff.mp (hσ_feas j)).2.2.1 k)
  have hR₀_tend : Tendsto (fun j ↦ (R₀ fun ω ↦ ψ₀ν (σ j) ((ξν (σ j) ω : EuclideanSpace ℝ (Fin r)),
        Fseq (τ j) (ξν (σ j) ω), heaviside (Gseq (τ j) (ξν (σ j) ω))) : EReal))
      atTop (𝓝 ((ψ₀ ((ξbar : EuclideanSpace ℝ (Fin r)), F ξbar,
        heaviside (G ξbar)) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.tendsto _ |>.comp <|
      tendsto_risk_comp_of_eventually_mem_C hψ₀_lim hR₀_const hR₀_cont hσ hFG_C hev_C
        hξ_sub hF_eval hev_heav
  let Fseq' := Function.extend σ (Fseq ∘ τ) (fun _ ↦ F)
  let Gseq' := Function.extend σ (Gseq ∘ τ) (fun _ ↦ G)
  have hh_sub : (h (F, G) : EReal) ≤
      liminf (fun j ↦ (hν (σ j) (Fseq (τ j), Gseq (τ j)) : EReal)) atTop :=
    (hh_liminf hF hG
      (extend_mem_of_strictMono hσ hF fun j ↦ (isTpContFeasible_iff.mp (hσ_feas j)).1)
      (extend_mem_of_strictMono hσ hG fun j ↦ (isTpContFeasible_iff.mp (hσ_feas j)).2.1)
      (tendsto_extend_of_strictMono hσ hF_sub) (tendsto_extend_of_strictMono hσ hG_sub)).trans
      ((hσ.tendsto_atTop.liminf_le_liminf_comp
        (u := fun ν ↦ (hν ν (Fseq' ν, Gseq' ν) : EReal))).trans_eq
        (liminf_congr (Eventually.of_forall fun j ↦ congrArg (fun x : ℝ ↦ (x : EReal)) <|
          congrArg (hν (σ j)) <| Prod.ext (hσ.injective.extend_apply (Fseq ∘ τ) (fun _ ↦ F) j)
            (hσ.injective.extend_apply (Gseq ∘ τ) (fun _ ↦ G) j))))
  suffices hsum_le : tpLimitPhi C ψ₀ ψ Fset Gset h ξbar ε δ (F, G) ≤
      liminf (fun j ↦ tpContPhi C (ψ₀ν (σ j)) (ψν (σ j)) R₀ R Fset Gset (hν (σ j))
        (ξν (σ j)) ε (δν (σ j)) (Fseq (τ j), Gseq (τ j))) atTop from
    hc_lt_phi.not_ge (hsum_le.trans <|
      (liminf_le_liminf (Eventually.of_forall fun j ↦ (hψ₁c (ψ₂ j)).le)).trans_eq (liminf_const c))
  rw [tpLimitPhi_of_feasible (ψ₀ := ψ₀) (h := h) (FG := (F, G)) hF hG
    (isActualFeasible_iff.mpr ⟨hFG_C, hψk_le⟩) hG_marg, EReal.coe_add]
  refine (add_le_add hR₀_tend.liminf_eq.ge hh_sub).trans (EReal.le_liminf_add.trans_eq ?_)
  exact liminf_congr (Eventually.of_forall fun j ↦ by
    dsimp only [Pi.add_apply]
    rw [tpContPhi_of_feasible (hσ_feas j), tpContObj_apply, EReal.coe_add])

/-- Epi-convergence liminf inequality for `tpContPhi` without monotonicity, shift invariance, or
Slater conditions. -/
lemma liminf_le_tpContPhi
    {Fseq : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin n))} {Gseq : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    {F : C(↥Ξ, EuclideanSpace ℝ (Fin n))} {G : C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    (hF : F ∈ Fset) (hG : G ∈ Gset)
    (hFseq : Tendsto Fseq atTop (𝓝 F)) (hGseq : Tendsto Gseq atTop (𝓝 G)) :
    tpContPhi C ψ₀ ψ R₀ R Fset Gset h (fun _ : Ω ↦ ξbar) ε δ (F, G) ≤
      liminf (fun ν ↦ tpContPhi C (ψ₀ν ν) (ψν ν) R₀ R Fset Gset (hν ν)
        (ξν ν) ε (δν ν) (Fseq ν, Gseq ν)) atTop := by
  rw [tpContPhi_const_eq_tpLimitPhi hR₀_const hR_const]
  exact liminf_le_tpLimitPhi hΞ hC hR₀_const hR₀_cont hR_const hR_cont hε hδν hξν
    hψ₀_lim hψ_lim hh_liminf tendsto_id hF hG hFseq hGseq

/-- Limiting performance bound for arbitrary sequences of feasible
decision rules without monotonicity of `R`, shift invariance, or Slater conditions. -/
theorem cor_convergence {γν : ℕ → ℝ}
    {Fhat : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin n))} {Ghat : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    {φ : ℕ → ℕ} {Fstar : C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    {Gstar : C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    (hfeas : ∀ ν, IsTpContFeasible C (ψν ν) R Fset Gset (ξν ν) ε (δν ν) (Fhat ν) (Ghat ν))
    (hbd : ∀ ν, tpContObj (ψ₀ν ν) R₀ (hν ν) (ξν ν) (Fhat ν) (Ghat ν) ≤ γν ν)
    (hφ : Tendsto φ atTop atTop) (hFstar : Fstar ∈ Fset) (hGstar : Gstar ∈ Gset)
    (hconv : Tendsto (fun j ↦ (Fhat (φ j), Ghat (φ j))) atTop (𝓝 (Fstar, Gstar)))
    (hγ_lt : liminf (fun j ↦ (γν (φ j) : EReal)) atTop < ⊤) :
    IsActualFeasible C ψ (ξbar : EuclideanSpace ℝ (Fin r))
        (Fstar ξbar) (heaviside (Gstar ξbar)) ∧
      (∀ᶠ j in atTop, ∀ ω, heaviside (Ghat (φ j) (ξν (φ j) ω)) = heaviside (Gstar ξbar)) ∧
      Gstar ξbar ∈ marginSet m ε δ ∧
      ((ψ₀ ((ξbar : EuclideanSpace ℝ (Fin r)), Fstar ξbar, heaviside (Gstar ξbar)) +
        h (Fstar, Gstar) : ℝ) : EReal) ≤ liminf (fun j ↦ (γν (φ j) : EReal)) atTop := by
  have hF_lim : Tendsto (fun j ↦ Fhat (φ j)) atTop (𝓝 Fstar) :=
    continuous_fst.tendsto _ |>.comp hconv
  have hG_lim : Tendsto (fun j ↦ Ghat (φ j)) atTop (𝓝 Gstar) :=
    continuous_snd.tendsto _ |>.comp hconv
  have hle_γ : tpLimitPhi C ψ₀ ψ Fset Gset h ξbar ε δ (Fstar, Gstar) ≤
      liminf (fun j ↦ (γν (φ j) : EReal)) atTop :=
    (liminf_le_tpLimitPhi hΞ hC hR₀_const hR₀_cont hR_const hR_cont hε hδν hξν
      hψ₀_lim hψ_lim hh_liminf hφ hFstar hGstar hF_lim hG_lim).trans
      (liminf_le_liminf <| Eventually.of_forall fun j ↦ by
        rw [tpContPhi_of_feasible (FG := (Fhat (φ j), Ghat (φ j))) (hfeas (φ j)),
          EReal.coe_le_coe_iff]; exact hbd (φ j))
  have hcond := tpLimitPhi_lt_top_iff.mp (hle_γ.trans_lt hγ_lt)
  rw [tpLimitPhi_of_feasible hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2] at hle_γ
  exact ⟨hcond.2.2.1, eventually_all.mpr fun ω ↦ eventually_heaviside_eq_of_tendsto_marginSet hε
    hcond.2.2.2 (tendsto_eval_of_tendsto hΞ hG_lim ((hξν ω).comp hφ)), hcond.2.2.2, hle_γ⟩

end LiminfOnly

section GammaAndMain

variable (hR_mono : ∀ k, Monotone (R k)) (hδ : (ε : EReal) < δ)
  (hF_shift : ∀ F ∈ Fset, ∀ a, F + ContinuousMap.const ↥Ξ a ∈ Fset)
  (hG_shift : ∀ G ∈ Gset, ∀ b, G + ContinuousMap.const ↥Ξ b ∈ Gset)
  (hh_tendsto : ∀ {F' G' Fseq' Gseq'}, F' ∈ Fset → G' ∈ Gset → (∀ ν, Fseq' ν ∈ Fset) →
    (∀ ν, Gseq' ν ∈ Gset) → Tendsto Fseq' atTop (𝓝 F') → Tendsto Gseq' atTop (𝓝 G') →
    Tendsto (fun ν ↦ hν ν (Fseq' ν, Gseq' ν)) atTop (𝓝 (h (F', G'))))
  (he_slater : ∀ F ∈ Fset, ∀ G ∈ Gset, G ξbar ∈ marginSet m ε δ →
    IsActualFeasible C ψ (ξbar : EuclideanSpace ℝ (Fin r)) (F ξbar) (heaviside (G ξbar)) →
    ∃ (xseq : ℕ → EuclideanSpace ℝ (Fin n)) (γseq : ℕ → ℝ),
      (∀ μ, 0 < γseq μ) ∧ Tendsto xseq atTop (𝓝 (F ξbar)) ∧ Tendsto γseq atTop (𝓝 0) ∧
      (∀ μ k, ψ k ((ξbar : EuclideanSpace ℝ (Fin r)), xseq μ, heaviside (G ξbar)) < 0) ∧
      ∀ μ z, z ∈ Metric.closedBall (xseq μ) (γseq μ) → (z, heaviside (G ξbar)) ∈ C)
include hR_mono hδ hF_shift hG_shift hh_tendsto he_slater

/-- Epi-convergence (`TauCeti.TendstoGamma`) of `(TP)^ν` restricted to `↥(Fset ×ˢ Gset)` toward
the limiting `tpContPhi` functional. -/
theorem tendstoGamma_tpContPhi :
    TauCeti.TendstoGamma
      (fun ν (FG : ↥(Fset ×ˢ Gset)) ↦
        tpContPhi C (ψ₀ν ν) (ψν ν) R₀ R Fset Gset (hν ν) (ξν ν) ε (δν ν) FG.1)
      (fun (FG : ↥(Fset ×ˢ Gset)) ↦
        tpContPhi C ψ₀ ψ R₀ R Fset Gset h (fun _ : Ω ↦ ξbar) ε δ FG.1) := by
  let _ := Fintype.ofFinite Ω
  refine ⟨fun FG u hu ↦ ?_, fun ⟨⟨F, G⟩, hF, hG⟩ ↦ ?_⟩
  · exact liminf_le_tpContPhi hΞ hC hR₀_const hR₀_cont hR_const hR_cont hε hδν hξν
      hψ₀_lim hψ_lim (fun hF' hG' hFs hGs htF htG ↦
        ((continuous_coe_real_ereal.tendsto _).comp
          (hh_tendsto hF' hG' hFs hGs htF htG)).liminf_eq.ge)
      FG.2.1 FG.2.2 ((continuous_fst.comp continuous_subtype_val).tendsto FG |>.comp hu)
      ((continuous_snd.comp continuous_subtype_val).tendsto FG |>.comp hu)
  · rw [tpContPhi_const_eq_tpLimitPhi hR₀_const hR_const]
    by_cases htop : tpLimitPhi C ψ₀ ψ Fset Gset h ξbar ε δ (F, G) = ⊤
    · exact ⟨fun _ ↦ ⟨(F, G), hF, hG⟩, tendsto_const_nhds, htop ▸ le_top⟩
    have hcond := tpLimitPhi_lt_top_iff.mp (lt_top_iff_ne_top.mpr htop)
    obtain ⟨Gseq, hGseq_mem, hGseq_lim, hGseq_marg⟩ :=
      exists_recovery_G hδ hδν hξν hG_shift hG hcond.2.2.2
    have hev_heav := eventually_all.mpr fun ω ↦ eventually_heaviside_eq_of_tendsto_marginSet hε
      hcond.2.2.2 (tendsto_eval_of_tendsto hΞ hGseq_lim (hξν ω))
    obtain ⟨xseq, γseq, hγ_pos, hx_lim, _, hψ_neg, hball_C⟩ :=
      he_slater F hF G hG hcond.2.2.2 hcond.2.2.1
    let Fbar μ := F + ContinuousMap.const ↥Ξ (xseq μ - F ξbar)
    have hμ_ev (μ : ℕ) : ∀ᶠ ν in atTop,
        (∀ ω k, ψν ν k ((ξν ν ω : EuclideanSpace ℝ (Fin r)), Fbar μ (ξν ν ω),
          heaviside (G ξbar)) ≤ 0) ∧ (∀ ω, (Fbar μ (ξν ν ω), heaviside (G ξbar)) ∈ C) := by
      have hFbar_eval ω : Tendsto (fun ν ↦ Fbar μ (ξν ν ω)) atTop (𝓝 (xseq μ)) :=
        (by simp only [Fbar, ContinuousMap.add_apply, ContinuousMap.const_apply, add_sub_cancel] :
          Fbar μ ξbar = xseq μ) ▸ (Fbar μ).continuous.tendsto ξbar |>.comp (hξν ω)
      have hC_ev ω := ((hFbar_eval ω).eventually
        (Metric.closedBall_mem_nhds _ (hγ_pos μ))).mono fun ν hν ↦ hball_C μ _ hν
      exact (eventually_all.mpr fun ω ↦ eventually_all.mpr fun k ↦
        ((tendsto_comp_of_eventually_mem_C (hψ_lim k) strictMono_id
          (hball_C μ _ (Metric.mem_closedBall_self (hγ_pos μ).le)) (hC_ev ω) (hξν ω)
          (hFbar_eval ω)).eventually_lt tendsto_const_nhds (hψ_neg μ k)).mono
          fun _ h ↦ h.le).and (eventually_all.mpr hC_ev)
    obtain ⟨κ, hκ_lim, hκ_ev⟩ := TauCeti.exists_tendsto_atTop_of_forall_eventually hμ_ev
    let Fseq ν := Fbar (κ ν)
    have hFseq_mem : ∀ ν, Fseq ν ∈ Fset := fun ν ↦ hF_shift F hF _
    have hFseq_lim := (tendsto_add_const_continuousMap F
      (by simpa only [sub_self] using hx_lim.sub_const (F ξbar))).comp hκ_lim
    have hev_feas : ∀ᶠ ν in atTop,
        IsTpContFeasible C (ψν ν) R Fset Gset (ξν ν) ε (δν ν) (Fseq ν) (Gseq ν) := by
      filter_upwards [hκ_ev, hev_heav, hGseq_marg] with ν hκν hheav hmarg
      refine isTpContFeasible_iff.mpr ⟨hFseq_mem ν, hGseq_mem ν, fun k ↦ ?_,
        fun ω ↦ by rw [hheav ω]; exact hκν.2 ω, hmarg⟩
      simpa only [Pi.zero_def, isRealRiskConstancy_iff.mp (hR_const k) 0] using
        hR_mono k (b := (0 : Ω → ℝ)) fun ω ↦ by dsimp only; rw [hheav ω]; exact hκν.1 ω k
    have hsum := (continuous_coe_real_ereal.tendsto _).comp <| by
      simpa only [id_eq, tpContObj_apply] using
        (tendsto_risk_comp_of_eventually_mem_C hψ₀_lim hR₀_const hR₀_cont strictMono_id
          hcond.2.2.1.1 (fun ω ↦ hκ_ev.mono fun ν h ↦ h.2 ω) hξν
          (fun ω ↦ tendsto_eval_of_tendsto hΞ hFseq_lim (hξν ω)) hev_heav).add
          (hh_tendsto hF hG hFseq_mem hGseq_mem hFseq_lim hGseq_lim)
    rw [tpLimitPhi_of_feasible hF hG hcond.2.2.1 hcond.2.2.2]
    refine ⟨fun ν ↦ ⟨(Fseq ν, Gseq ν), hFseq_mem ν, hGseq_mem ν⟩,
      tendsto_subtype_rng.mpr (hFseq_lim.prodMk_nhds hGseq_lim),
      (hsum.congr' (hev_feas.mono fun ν hν ↦
        (tpContPhi_of_feasible (FG := (Fseq ν, Gseq ν)) hν).symm)).limsup_eq.le⟩

section ConvergenceTheorems

variable {τν : ℕ → ℝ} {Fhat : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin n))}
  {Ghat : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin m))} {φ : ℕ → ℕ}
  {Fstar : C(↥Ξ, EuclideanSpace ℝ (Fin n))} {Gstar : C(↥Ξ, EuclideanSpace ℝ (Fin m))}
  (hh_shift : ∀ F ∈ Fset, ∀ G ∈ Gset, ∀ a b,
    h (F + ContinuousMap.const ↥Ξ a, G + ContinuousMap.const ↥Ξ b) = h (F, G))
  (he_feas : ∃ F ∈ Fset, ∃ G ∈ Gset, G ξbar ∈ marginSet m ε δ ∧
    IsActualFeasible C ψ (ξbar : EuclideanSpace ℝ (Fin r)) (F ξbar) (heaviside (G ξbar)))
  (hτ : Tendsto τν atTop (𝓝 0))
  (hmin : ∀ ν, IsTpContTauMinimizer C (ψ₀ν ν) (ψν ν) R₀ R Fset Gset (hν ν) (ξν ν)
    ε (δν ν) (τν ν) (Fhat ν, Ghat ν))
  (hφ : Tendsto φ atTop atTop) (hFstar : Fstar ∈ Fset) (hGstar : Gstar ∈ Gset)
  (hconv : Tendsto (fun j ↦ (Fhat (φ j), Ghat (φ j))) atTop (𝓝 (Fstar, Gstar)))
include hh_shift he_feas hτ hmin hφ hFstar hGstar hconv

omit hh_shift in
private lemma minOn_iInf_and_feasible_of_tauMinimizer :
    IsMinOn (fun FG : ↥(Fset ×ˢ Gset) ↦ tpLimitPhi C ψ₀ ψ Fset Gset h ξbar ε δ FG.1)
        univ ⟨(Fstar, Gstar), hFstar, hGstar⟩ ∧
      Tendsto (fun j ↦ tpContMinVal C (ψ₀ν (φ j)) (ψν (φ j)) R₀ R Fset Gset
          (hν (φ j)) (ξν (φ j)) ε (δν (φ j)))
        atTop (𝓝 (⨅ FG : ↥(Fset ×ˢ Gset), tpLimitPhi C ψ₀ ψ Fset Gset h ξbar ε δ FG.1)) ∧
      (IsActualFeasible C ψ (ξbar : EuclideanSpace ℝ (Fin r)) (Fstar ξbar)
        (heaviside (Gstar ξbar)) ∧ Gstar ξbar ∈ marginSet m ε δ) := by
  have hg := tendstoGamma_tpContPhi hΞ hC hR₀_const hR₀_cont hR_const hR_cont hε hδν hξν
    hψ₀_lim hψ_lim hR_mono hδ hF_shift hG_shift hh_tendsto he_slater
  simp only [tpContPhi_const_eq_tpLimitPhi hR₀_const hR_const] at hg
  let u : ℕ → ↥(Fset ×ˢ Gset) := fun ν ↦ ⟨(Fhat ν, Ghat ν),
    (isTpContFeasible_iff.mp (hmin ν).1).1, (isTpContFeasible_iff.mp (hmin ν).1).2.1⟩
  have hmin_sub : ∀ᶠ j in atTop,
      tpContPhi C (ψ₀ν (φ j)) (ψν (φ j)) R₀ R Fset Gset (hν (φ j)) (ξν (φ j)) ε (δν (φ j))
          (u (φ j)).1 ≤
        (⨅ FG : ↥(Fset ×ˢ Gset), tpContPhi C (ψ₀ν (φ j)) (ψν (φ j)) R₀ R Fset Gset
            (hν (φ j)) (ξν (φ j)) ε (δν (φ j)) FG.1) + (τν (φ j) : EReal) :=
    Eventually.of_forall fun j ↦ by
      dsimp only [u]; rw [tpContPhi_of_feasible (FG := (Fhat (φ j), Ghat (φ j))) (hmin (φ j)).1,
        tpContPhi_iInf_subtype]; exact (hmin (φ j)).2
  have hu_lim : Tendsto (u ∘ φ) atTop (𝓝 ⟨(Fstar, Gstar), hFstar, hGstar⟩) :=
    tendsto_subtype_rng.mpr hconv
  have hmin_lim := hg.isMinOn_of_tendsto_of_tendsto_zero hφ hu_lim hmin_sub (hτ.comp hφ)
  obtain ⟨F₀, hF₀, G₀, hG₀, hmarg₀, hact₀⟩ := he_feas
  have hcond := tpLimitPhi_lt_top_iff.mp <| (hmin_lim (mem_univ ⟨(F₀, G₀), hF₀, hG₀⟩)).trans_lt
    (by dsimp only; rw [tpLimitPhi_of_feasible hF₀ hG₀ hact₀ hmarg₀]; exact EReal.coe_lt_top _)
  refine ⟨hmin_lim, ?_, hcond.2.2.1, hcond.2.2.2⟩
  simpa only [tpContPhi_iInf_subtype] using
    hg.tendsto_iInf_of_tendsto_of_tendsto_zero hφ hu_lim hmin_sub (hτ.comp hφ)

/-- Main local consistency theorem. -/
theorem thm_convergence (hC_bin : ∀ xy ∈ C, xy.2 ∈ binaryVecSet m) :
    (∀ᶠ j in atTop, ∀ ω, heaviside (Ghat (φ j) (ξν (φ j) ω)) = heaviside (Gstar ξbar)) ∧
      Gstar ξbar ∈ marginSet m ε δ ∧
      IsActualTauMinimizer C ψ₀ ψ (ξbar : EuclideanSpace ℝ (Fin r)) 0
        (Fstar ξbar) (heaviside (Gstar ξbar)) ∧
      Tendsto (fun j ↦ (tpContObj (ψ₀ν (φ j)) R₀ (hν (φ j)) (ξν (φ j))
          (Fhat (φ j)) (Ghat (φ j)) : EReal))
        atTop (𝓝 (actualMinVal C ψ₀ ψ (ξbar : EuclideanSpace ℝ (Fin r)) +
          (h (Fstar, Gstar) : EReal))) := by
  have ⟨hmin_lim, hinf_lim, hact_star, hmarg_star⟩ :=
    minOn_iInf_and_feasible_of_tauMinimizer hΞ hC hR₀_const hR₀_cont hR_const hR_cont hε hδν hξν
      hψ₀_lim hψ_lim hR_mono hδ hF_shift hG_shift hh_tendsto he_slater he_feas hτ hmin hφ hFstar
      hGstar hconv
  have htau : IsActualTauMinimizer C ψ₀ ψ (ξbar : EuclideanSpace ℝ (Fin r)) 0
      (Fstar ξbar) (heaviside (Gstar ξbar)) := by
    refine isActualTauMinimizer_zero_iff.mpr ⟨hact_star, fun x y hxy ↦ ?_⟩
    obtain ⟨v, hvmarg, hvheav⟩ := exists_mem_marginSet_heaviside_eq hε hδ.le (hC_bin _ hxy.1)
    let F' := Fstar + ContinuousMap.const ↥Ξ (x - Fstar ξbar)
    let G' := Gstar + ContinuousMap.const ↥Ξ (v - Gstar ξbar)
    have hFGx : F' ξbar = x ∧ G' ξbar = v := ⟨add_sub_cancel _ _, add_sub_cancel _ _⟩
    have hle : tpLimitPhi C ψ₀ ψ Fset Gset h ξbar ε δ (Fstar, Gstar) ≤
        tpLimitPhi C ψ₀ ψ Fset Gset h ξbar ε δ (F', G') :=
      hmin_lim (mem_univ ⟨(F', G'), hF_shift Fstar hFstar _, hG_shift Gstar hGstar _⟩)
    rw [tpLimitPhi_of_feasible hFstar hGstar hact_star hmarg_star,
      tpLimitPhi_of_feasible (FG := (F', G')) (hF_shift Fstar hFstar _) (hG_shift Gstar hGstar _)
        (by rwa [hFGx.1, hFGx.2, hvheav]) (by rwa [hFGx.2]),
      hFGx.1, hFGx.2, hvheav, hh_shift Fstar hFstar Gstar hGstar _ _, EReal.coe_le_coe_iff] at hle
    linarith
  have hmin_val_eq : (ψ₀ ((ξbar : EuclideanSpace ℝ (Fin r)), Fstar ξbar,
      heaviside (Gstar ξbar)) : EReal) = actualMinVal C ψ₀ ψ (ξbar : EuclideanSpace ℝ (Fin r)) :=
    le_antisymm (by simpa only [EReal.coe_zero, add_zero] using htau.2)
      (actualMinVal_le_of_feasible hact_star)
  have hiInf_eq : (⨅ FG : ↥(Fset ×ˢ Gset), tpLimitPhi C ψ₀ ψ Fset Gset h ξbar ε δ FG.1) =
      actualMinVal C ψ₀ ψ (ξbar : EuclideanSpace ℝ (Fin r)) + (h (Fstar, Gstar) : EReal) := by
    rw [le_antisymm (iInf_le (fun FG : ↥(Fset ×ˢ Gset) ↦ _) ⟨(Fstar, Gstar), hFstar, hGstar⟩)
      (le_iInf fun FG ↦ hmin_lim (mem_univ FG)),
      tpLimitPhi_of_feasible hFstar hGstar hact_star hmarg_star, EReal.coe_add, hmin_val_eq]
  rw [hiInf_eq] at hinf_lim
  refine ⟨eventually_all.mpr fun ω ↦ eventually_heaviside_eq_of_tendsto_marginSet hε hmarg_star
      (tendsto_eval_of_tendsto hΞ (continuous_snd.tendsto _ |>.comp hconv) ((hξν ω).comp hφ)),
    hmarg_star, htau, tendsto_of_tendsto_of_tendsto_of_le_of_le hinf_lim ?_
      (fun j ↦ tpContMinVal_le_of_feasible (hmin (φ j)).1) (fun j ↦ (hmin (φ j)).2)⟩
  simpa only [Function.comp_def, EReal.coe_zero, add_zero] using
    (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot 0))
      (Or.inr (EReal.coe_ne_top 0))).tendsto.comp
      (hinf_lim.prodMk_nhds (EReal.tendsto_coe.mpr (hτ.comp hφ)))

/-- Repaired constant-mapping regularization corollary (`\label{thm:convergence}`, line 303),
requiring `h (0, 0) = 0` alongside `0 ∈ Fset`, `0 ∈ Gset`, and `h ≥ 0`. -/
theorem thm_convergence_const_reg
    (hF₀ : (0 : C(↥Ξ, EuclideanSpace ℝ (Fin n))) ∈ Fset)
    (hG₀ : (0 : C(↥Ξ, EuclideanSpace ℝ (Fin m))) ∈ Gset)
    (hh_nonneg : 0 ≤ h (Fstar, Gstar)) (hh_zero : h (0, 0) = 0)
    (hh_const : ∀ F ∈ Fset, ∀ G ∈ Gset, h (F, G) = 0 →
      (∃ cF, ∀ ξ', F ξ' = cF) ∧ (∃ cG, ∀ ξ', G ξ' = cG)) :
    (∃ cF, ∀ ξ', Fstar ξ' = cF) ∧ (∃ cG, ∀ ξ', Gstar ξ' = cG) ∧ h (Fstar, Gstar) = 0 := by
  have ⟨hmin_lim, _, hact_star, hmarg_star⟩ :=
    minOn_iInf_and_feasible_of_tauMinimizer hΞ hC hR₀_const hR₀_cont hR_const hR_cont hε hδν hξν
      hψ₀_lim hψ_lim hR_mono hδ hF_shift hG_shift hh_tendsto he_slater he_feas hτ hmin hφ hFstar
      hGstar hconv
  let Fss := ContinuousMap.const ↥Ξ (Fstar ξbar); let Gss := ContinuousMap.const ↥Ξ (Gstar ξbar)
  have hFss : Fss ∈ Fset := by simpa only [zero_add] using hF_shift 0 hF₀ (Fstar ξbar)
  have hGss : Gss ∈ Gset := by simpa only [zero_add] using hG_shift 0 hG₀ (Gstar ξbar)
  have hh_ss : h (Fss, Gss) = 0 := by
    simpa only [zero_add, hh_zero] using hh_shift 0 hF₀ 0 hG₀ (Fstar ξbar) (Gstar ξbar)
  have hle : tpLimitPhi C ψ₀ ψ Fset Gset h ξbar ε δ (Fstar, Gstar) ≤
      tpLimitPhi C ψ₀ ψ Fset Gset h ξbar ε δ (Fss, Gss) :=
    hmin_lim (mem_univ ⟨(Fss, Gss), hFss, hGss⟩)
  rw [tpLimitPhi_of_feasible hFstar hGstar hact_star hmarg_star,
    tpLimitPhi_of_feasible (FG := (Fss, Gss)) hFss hGss hact_star hmarg_star,
    hh_ss, add_zero, EReal.coe_le_coe_iff] at hle
  simp only [Fss, Gss, ContinuousMap.const_apply] at hle
  have hh_eq : h (Fstar, Gstar) = 0 := le_antisymm (by linarith) hh_nonneg
  exact ⟨(hh_const _ hFstar _ hGstar hh_eq).1, (hh_const _ hFstar _ hGstar hh_eq).2, hh_eq⟩

end ConvergenceTheorems

end GammaAndMain

end SharedLiminfHyp

end LiminfAndMain

section NoIneq

/-- Repaired local consistency without inequality constraints,
supplying the `C`-interiority condition corresponding to `(e)` when `q = 0`. -/
theorem cor_convergenceNoIneq {Ω : Type*} [Finite Ω] [Nonempty Ω] {r n m : ℕ}
    {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {R₀ : (Ω → ℝ) → ℝ} {Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    {Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    {h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ}
    {ξbar : ↥Ξ} {ξν : ℕ → Ω → ↥Ξ} {ε : ℝ} {δ : EReal} {δν : ℕ → EReal} {τν : ℕ → ℝ}
    {Fhat : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin n))} {Ghat : ℕ → C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    {φ : ℕ → ℕ} {Fstar : C(↥Ξ, EuclideanSpace ℝ (Fin n))} {Gstar : C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    (hΞ : IsCompact Ξ) (hC : IsClosed C) (hC_bin : ∀ xy ∈ C, xy.2 ∈ binaryVecSet m)
    (hC_int : ∀ x y, (x, y) ∈ C → x ∈ closure (interior {z | (z, y) ∈ C}))
    (hψ₀_cont : Continuous ψ₀) (hR₀_const : IsRealRiskConstancy R₀) (hR₀_cont : Continuous R₀)
    (hε : 0 < ε) (hδ : (ε : EReal) < δ) (hδν : Tendsto δν atTop (𝓝 δ))
    (hξν : ∀ ω, Tendsto (fun ν ↦ ξν ν ω) atTop (𝓝 ξbar))
    (hF_shift : ∀ F ∈ Fset, ∀ a, F + ContinuousMap.const ↥Ξ a ∈ Fset)
    (hG_shift : ∀ G ∈ Gset, ∀ b, G + ContinuousMap.const ↥Ξ b ∈ Gset)
    (hh_cont : ContinuousOn h (Fset ×ˢ Gset))
    (hh_shift : ∀ F ∈ Fset, ∀ G ∈ Gset, ∀ a b,
      h (F + ContinuousMap.const ↥Ξ a, G + ContinuousMap.const ↥Ξ b) = h (F, G))
    (hτ : Tendsto τν atTop (𝓝 0)) (hmin : ∀ ν, IsTpContTauMinimizer C ψ₀ Fin.elim0
      R₀ Fin.elim0 Fset Gset h (ξν ν) ε (δν ν) (τν ν) (Fhat ν, Ghat ν))
    (hφ : Tendsto φ atTop atTop) (hFstar : Fstar ∈ Fset) (hGstar : Gstar ∈ Gset)
    (hconv : Tendsto (fun j ↦ (Fhat (φ j), Ghat (φ j))) atTop (𝓝 (Fstar, Gstar))) :
    IsActualTauMinimizer C ψ₀ Fin.elim0 (ξbar : EuclideanSpace ℝ (Fin r)) 0
      (Fstar ξbar) (heaviside (Gstar ξbar)) := by
  let ω₀ : Ω := Classical.arbitrary Ω
  have hG_lim := continuous_snd.tendsto _ |>.comp hconv
  have hGstar_marg := mem_marginSet_of_tendsto hΞ hG_lim ((hξν ω₀).comp hφ) (hδν.comp hφ)
    (Eventually.of_forall fun j ↦ (isTpContFeasible_iff.mp (hmin (φ j)).1).2.2.2.2 ω₀)
  have hFG_C : (Fstar ξbar, heaviside (Gstar ξbar)) ∈ C :=
    hC.mem_of_tendsto ((tendsto_eval_of_tendsto hΞ (continuous_fst.tendsto _ |>.comp hconv)
      ((hξν ω₀).comp hφ)).prodMk_nhds tendsto_const_nhds)
      ((eventually_heaviside_eq_of_tendsto_marginSet hε hGstar_marg
        (tendsto_eval_of_tendsto hΞ hG_lim ((hξν ω₀).comp hφ))).mono fun j hj ↦ by
          rw [← hj]; exact (isTpContFeasible_iff.mp (hmin (φ j)).1).2.2.2.1 ω₀)
  refine (thm_convergence hΞ hC hR₀_const hR₀_cont (fun k ↦ Fin.elim0 k) (fun k ↦ Fin.elim0 k)
    hε hδν hξν (fun ξ' _ _ _ _ _ _ hξs hxs ↦ (hψ₀_cont.tendsto _).comp
      ((continuous_subtype_val.tendsto ξ' |>.comp hξs).prodMk_nhds
        (hxs.prodMk_nhds tendsto_const_nhds)))
    (fun k ↦ Fin.elim0 k) (fun k ↦ Fin.elim0 k) hδ hF_shift hG_shift
    (fun hF' hG' hFs hGs htF htG ↦ (hh_cont _ ⟨hF', hG'⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨htF.prodMk_nhds htG, Eventually.of_forall fun ν ↦
        ⟨hFs ν, hGs ν⟩⟩)) ?_ hh_shift ⟨Fstar, hFstar, Gstar, hGstar, hGstar_marg,
      isActualFeasible_finZero_iff.mpr hFG_C⟩ hτ hmin hφ hFstar hGstar hconv hC_bin).2.2.1
  intro F _ G _ _ hact
  choose xseq hxS hxdist using fun μ : ℕ ↦ by
    simpa only [dist_comm] using Metric.mem_closure_iff.mp
      (hC_int _ _ (isActualFeasible_iff.mp hact).1) (1 / ((μ : ℝ) + 1)) (by positivity)
  choose rseq hrpos hrsub using fun μ ↦
    Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds (hxS μ))
  exact ⟨xseq, fun μ ↦ min (rseq μ) (1 / ((μ : ℝ) + 1)), fun μ ↦ lt_min (hrpos μ) (by positivity),
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun μ ↦ (hxdist μ).le) tendsto_one_div_add_atTop_nhds_zero_nat),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun μ ↦ (lt_min (hrpos μ) (by positivity)).le)
      (fun μ ↦ min_le_right _ _),
    fun _ k ↦ Fin.elim0 k, fun μ z hz ↦ interior_subset (s := {z | (z, heaviside (G ξbar)) ∈ C})
      (hrsub μ ((Metric.mem_closedBall.mp hz).trans (min_le_left _ _)))⟩

end NoIneq

end Papers.arxiv_2310_09844

end
