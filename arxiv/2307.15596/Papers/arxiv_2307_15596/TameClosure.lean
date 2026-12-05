module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris Mordukhovich, Vo
   Thanh Phat, Dat Ba Tran, "Inexact proximal methods for weakly convex functions",
   arXiv:2307.15596, https://arxiv.org/abs/2307.15596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15596/README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
public import PaperLib.Analysis.AnalyticOMinimality.GabrielovSubanalytic
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import PaperLib.Geometry.RealAlgebraic.Subanalytic.Basic
public import PaperLib.Geometry.RealAlgebraic.Subanalytic.DefinableBridge
public import PaperLib.Geometry.RealAlgebraic.Subanalytic.Lojasiewicz
public import PaperLib.Optimization.VariationalAnalysis.AsplundEnvelope
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import PaperLib.Optimization.VariationalAnalysis.OMinimalKL
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2307_15596.Defs

import PaperLib.Analysis.AnalyticOMinimality.DefinableMap
import Papers.arxiv_2307_15596.Preliminaries

/-!
# Section 2.3 (Part 1): Subanalytic and Semialgebraic Closure (`Remarks 2.14–2.15`)

Formalization of `Remark 2.14` (canonical subanalytic closure on `Subanalytic.*` and sharpness of
continuity for preimages) and `Remark 2.15` (semialgebraic and o-minimal closure of operations,
marginal infima, Moreau envelopes, subanalytic embeddings, and subdifferential graphs) for
`arXiv:2307.15596v1` ("Inexact Proximal Methods for Weakly Convex Functions" by Pham Duy Khanh,
Boris S. Mordukhovich, Vo Thanh Phat, and Dat Ba Tran), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Remark 2.14` (canonical `Subanalytic.*` closure & sharpness): `subanalytic_closure_union_inter`,
  `subanalytic_closure_biUnion_biInter`, `subanalytic_closure_prod`, `subanalytic_closure_comp`,
  `subanalytic_closure_alg`, `subanalytic_of_analyticOnNhd`, `subanalytic_preimage`,
  `subanalytic_tuple_map`, `not_subanalytic_preimage_discontinuous`.
- `Remark 2.15(i)–(iii)` (semialgebraic & o-minimal closure + `⊥`-necessity witnesses):
  `semialgebraic_closure_add_mul`, `semialgebraic_closure_comp`,
  `isDefinable_marginal_inf_graph`, `isDefinableEReal_marginal_inf`,
  `isSemialgebraic_marginal_inf_graph`, `isSemialgebraic_marginal_inf`,
  `isDefinable_highOrderMoreauEnv_graph`, `isDefinableEReal_highOrderMoreauEnv`,
  `isSemialgebraic_highOrderMoreauEnv_graph`, `isSemialgebraicEReal_highOrderMoreauEnv`,
  `isDefinableEReal_highOrderMoreauEnv_of_weaklyConvex`,
  `isSemialgebraicEReal_highOrderMoreauEnv_of_weaklyConvex`,
  `counterexample_moreauEnv_semialgebraic_eq_bot`, `counterexample_marginal_inf_eq_bot`.
- `Remark 2.15(iv)` (semialgebraic to subanalytic & `ℝ_an` bridge):
  `isSubanalytic_of_isSemialgebraic`, `isSubanalyticMap_of_isSemialgebraicMap`,
  `isSubanalytic_graph_of_isSemialgebraicEReal`,
  `isDefinable_restrictedAnalytic_of_isSemialgebraic`,
  `isDefinableEReal_restrictedAnalytic_of_isSemialgebraicEReal`.
- Coordinate dual & subdifferential graphs (`Remark 2.15(v)`): `coordDual`, `coordDual_def`,
  `coordDual_apply`, `coordDual_of_clm`, `norm_coordDual`, `isDefinable_frechetSubdiff_graph`,
  `isDefinable_limitingSubdiff_graph`, `isSemialgebraic_frechetSubdiff_graph`,
  `isSemialgebraic_limitingSubdiff_graph`, `isSemialgebraic_innerFrechetSubdiff_graph`,
  `isSemialgebraic_innerLimitingSubdiff_graph`.
-/

public section

namespace Papers.arxiv_2307_15596

open Filter Set Real.OMinimalStructure
open PaperLib
open scoped Topology ENNReal InnerProductSpace NNReal

/-! ### Subanalytic and Semialgebraic Closure (`Remarks 2.14–2.15`) -/

section TameClosure

private def fin1CLE : (Fin 1 → ℝ) ≃L[ℝ] ℝ where
  toFun x := x 0
  invFun t _ := t
  left_inv _ := funext <| Fin.forall_fin_one.2 rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_apply 0
  continuous_invFun := continuous_pi fun _ ↦ continuous_id

private lemma isSubanalyticMap_invZero :
    Subanalytic.IsSubanalyticMap (fun x : ℝ ↦ if x = 0 then 0 else x⁻¹) := by
  let S₀ : Set (Fin 1 → ℝ) := {x | x 0 = 0}
  have hS₀ : TauCeti.IsSemialgebraic S₀ := by
    simpa [S₀] using TauCeti.isSemialgebraic_eval_eq_zero (MvPolynomial.X (0 : Fin 1))
  let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ if x 0 = 0 then 0 else (x 0)⁻¹
  have hg₀ : TauCeti.IsSemialgebraicOn g (univ ∩ S₀) :=
    (TauCeti.isSemialgebraicOn_const (fun _ : Fin 1 ↦ (0 : ℝ))
      (TauCeti.isSemialgebraic_univ.inter hS₀)).congr fun x hx ↦ by
      have hx0 : x 0 = 0 := hx.2
      ext _; simp [g, hx0]
  have hg₁' : TauCeti.IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ (x 0)⁻¹)
      (univ \ S₀) := by
    refine TauCeti.isSemialgebraicOn_of_forall_eq_iff
      (TauCeti.isSemialgebraic_univ.sdiff hS₀)
      (fun _ : Unit ↦ MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inl 0) - 1)
      fun x hx y ↦ ?_
    have hx0 : x 0 ≠ 0 := hx.2
    simp only [funext_iff, Unique.forall_iff, map_sub, map_mul,
      MvPolynomial.eval_X, map_one, Sum.elim_inr, Sum.elim_inl, sub_eq_zero]
    rw [congrArg y (Subsingleton.elim default 0), mul_eq_one_iff_eq_inv₀ hx0, eq_comm]
  have hg₁ : TauCeti.IsSemialgebraicOn g (univ \ S₀) :=
    hg₁'.congr fun x hx ↦ by
      have hx0 : x 0 ≠ 0 := hx.2
      ext _; simp [g, hx0]
  have hg_sub : Subanalytic.IsSubanalyticMap g :=
    Subanalytic.IsSubanalyticMap.of_isSemialgebraicMap
      (TauCeti.isSemialgebraicOn_univ.1 (hg₀.glue hg₁ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)))
  have h1 : Subanalytic.IsSubanalyticOn (fin1CLE ∘ g) univ :=
    (Subanalytic.isSubanalyticOn_comp_cle_iff fin1CLE).2
      (Subanalytic.isSubanalyticOn_univ.2 hg_sub)
  have h2 : Subanalytic.IsSubanalyticOn ((fin1CLE ∘ g) ∘ fin1CLE.symm) (fin1CLE '' univ) :=
    (Subanalytic.isSubanalyticOn_image_cle_iff fin1CLE).2 h1
  rw [Set.image_univ_of_surjective fin1CLE.surjective, Subanalytic.isSubanalyticOn_univ] at h2
  exact h2

/-- `Remark 2.14(i)`: globally subanalytic sets in a real normed space are closed under finite
unions and intersections. -/
theorem subanalytic_closure_union_inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hA : Subanalytic.IsSubanalytic A) (hB : Subanalytic.IsSubanalytic B) :
    Subanalytic.IsSubanalytic (A ∪ B) ∧ Subanalytic.IsSubanalytic (A ∩ B) :=
  ⟨hA.union hB, hA.inter hB⟩

/-- `Remark 2.14(i)` (finite indexed unions and intersections): finite set-indexed unions and
intersections of subanalytic sets are subanalytic. -/
theorem subanalytic_closure_biUnion_biInter {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ι} (hI : I.Finite) {S : ι → Set E}
    (hS : ∀ i ∈ I, Subanalytic.IsSubanalytic (S i)) :
    Subanalytic.IsSubanalytic (⋃ i ∈ I, S i) ∧ Subanalytic.IsSubanalytic (⋂ i ∈ I, S i) :=
  ⟨.biUnion hI hS, .biInter hI hS⟩

/-- `Remark 2.14(ii)`: the Cartesian product of subanalytic sets is subanalytic. -/
theorem subanalytic_closure_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set E} {B : Set F}
    (hA : Subanalytic.IsSubanalytic A) (hB : Subanalytic.IsSubanalytic B) :
    Subanalytic.IsSubanalytic (A ×ˢ B) :=
  hA.prod hB

/-- `Remark 2.14(iii)` (composition): if `f : E → F` is continuous and subanalytic (`F`
finite-dimensional) and `g : F → G` is subanalytic, then `g ∘ f` is subanalytic. -/
theorem subanalytic_closure_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {g : F → G}
    (hf : Subanalytic.IsSubanalyticMap f) (hfc : Continuous f)
    (hg : Subanalytic.IsSubanalyticMap g) :
    Subanalytic.IsSubanalyticMap (g ∘ f) :=
  Subanalytic.isSubanalyticOn_univ.1 <|
    (Subanalytic.isSubanalyticOn_univ.2 hf).comp_of_continuousOn isClosed_univ
      hfc.continuousOn (Subanalytic.isSubanalyticOn_univ.2 hg) (mapsTo_univ f univ)

/-- `Remark 2.14(iii)` (algebraic operations): continuous subanalytic real-valued functions are
closed under addition, subtraction, multiplication, and nonvanishing division. -/
theorem subanalytic_closure_alg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : Subanalytic.IsSubanalyticMap f) (hg : Subanalytic.IsSubanalyticMap g)
    (hfc : Continuous f) (hgc : Continuous g) :
    Subanalytic.IsSubanalyticMap (fun x ↦ f x + g x) ∧
      Subanalytic.IsSubanalyticMap (fun x ↦ f x - g x) ∧
      Subanalytic.IsSubanalyticMap (fun x ↦ f x * g x) ∧
      ((∀ x, g x ≠ 0) → Subanalytic.IsSubanalyticMap (fun x ↦ f x / g x)) := by
  have hf' := Subanalytic.isSubanalyticOn_univ.2 hf
  have hg' := Subanalytic.isSubanalyticOn_univ.2 hg
  refine ⟨Subanalytic.isSubanalyticOn_univ.1
      (hf'.add_of_continuousOn isClosed_univ hg' hfc.continuousOn hgc.continuousOn),
    Subanalytic.isSubanalyticOn_univ.1
      (hf'.sub_of_continuousOn isClosed_univ hg' hfc.continuousOn hgc.continuousOn),
    Subanalytic.isSubanalyticOn_univ.1
      (hf'.mul_of_continuousOn isClosed_univ hg' hfc.continuousOn hgc.continuousOn),
    fun hne ↦ ?_⟩
  have hinv : Subanalytic.IsSubanalyticOn (fun x ↦ (g x)⁻¹) univ :=
    (hg'.comp_of_continuousOn isClosed_univ hgc.continuousOn
      (Subanalytic.isSubanalyticOn_univ.2 isSubanalyticMap_invZero)
      (mapsTo_univ g univ)).congr fun x _ ↦ ite_eq_right (hne x)
  exact Subanalytic.isSubanalyticOn_univ.1 <|
    (hf'.mul_of_continuousOn isClosed_univ hinv hfc.continuousOn
      (hgc.inv₀ hne).continuousOn).congr fun x _ ↦ (div_eq_mul_inv (f x) (g x)).symm

/-- `Remark 2.14(iv)`: every globally real-analytic map into a finite-dimensional real normed space
is subanalytic. -/
theorem subanalytic_of_analyticOnNhd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf : AnalyticOnNhd ℝ f Set.univ) :
    Subanalytic.IsSubanalyticMap f :=
  hf.isSubanalyticMap

/-- `Remark 2.14(v)`: the preimage `f ⁻¹' T` of a subanalytic set `T` under a continuous
subanalytic map `f` into a finite-dimensional space is subanalytic. -/
theorem subanalytic_preimage {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {T : Set F} (hf : Subanalytic.IsSubanalyticMap f) (hfc : Continuous f)
    (hT : Subanalytic.IsSubanalytic T) :
    Subanalytic.IsSubanalytic (f ⁻¹' T) := by
  simpa only [univ_inter] using
    (Subanalytic.isSubanalyticOn_univ.2 hf).preimage_of_continuousOn isClosed_univ
      hfc.continuousOn hT

/-- `Remark 2.14` (tuple bundling): if `f_1, …, f_m : E → F` are subanalytic maps, then
`x ↦ (f_1 x, …, f_m x)` is a subanalytic map. -/
theorem subanalytic_tuple_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {f : Fin m → E → F}
    (hf : ∀ j : Fin m, Subanalytic.IsSubanalyticMap (f j)) :
    Subanalytic.IsSubanalyticMap (fun x j ↦ f j x) :=
  Subanalytic.IsSubanalyticMap.pi hf

/-- Sharpness of continuity in `Remark 2.14(v)`: for the discontinuous subanalytic map
`f(x) = if x = 0 then 0 else x⁻¹` and the subanalytic set `T = {n + 1 | n : ℕ}`, the preimage
`f ⁻¹' T = {1 / (n + 1) | n : ℕ}` is not subanalytic. -/
theorem not_subanalytic_preimage_discontinuous :
    let f : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x⁻¹
    let T : Set ℝ := Set.range (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))
    Subanalytic.IsSubanalyticMap f ∧ Subanalytic.IsSubanalytic T ∧
      ¬ Subanalytic.IsSubanalytic (f ⁻¹' T) := by
  intro f T
  refine ⟨isSubanalyticMap_invZero, ?_, ?_⟩
  · let s : ℕ → Set ℝ := fun n ↦ {((n + 1 : ℕ) : ℝ)}
    have hfin : LocallyFinite s := fun x ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (x + 1)
      refine ⟨Metric.ball x (1 / 2), Metric.ball_mem_nhds x (by norm_num),
        (Set.finite_lt_nat N).subset fun n ⟨y, hys, hyb⟩ ↦ ?_⟩
      obtain rfl : y = ((n + 1 : ℕ) : ℝ) := hys
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hyb
      have hlt : (n : ℝ) < (N : ℝ) := by push_cast at hyb ⊢; linarith
      exact Nat.cast_lt.1 hlt
    have hT_eq : T = ⋃ n : ℕ, s n := by ext y; simp [T, s, eq_comm]
    rw [hT_eq]
    exact PaperLib.LocallyFinite.isSubanalytic_iUnion hfin fun n ↦
      Subanalytic.isSubanalytic_singleton _
  · intro hpre
    let S : Set ℝ := (f ⁻¹' T) ∩ Icc 0 1
    have hS_sub : Subanalytic.IsSubanalytic S := hpre.inter Subanalytic.isSubanalytic_Icc
    have hS_bdd : Bornology.IsBounded S :=
      (Metric.isBounded_Icc (0 : ℝ) 1).subset inter_subset_right
    have hS1_sub : Subanalytic.IsSubanalytic (fin1CLE.symm '' S) :=
      (PaperLib.ContinuousLinearEquiv.isSubanalytic_image_iff fin1CLE.symm).2 hS_sub
    have hS1_bdd : Bornology.IsBounded (fin1CLE.symm '' S) :=
      fin1CLE.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hS_bdd
    have hS1_def : Real.restrictedAnalyticOMinimalStructure.IsDefinable (fin1CLE.symm '' S) :=
      PaperLib.Bornology.IsBounded.isDefinable_restrictedAnalytic_of_isSubanalytic
        hS1_bdd hS1_sub
    have hS_fupi : S.IsFiniteUnionOfPointsAndIntervals := by
      have h := hS1_def.isFiniteUnionOfPointsAndIntervals_fin_one
      have heq : {t : ℝ | ![t] ∈ fin1CLE.symm '' S} = S := by
        ext t
        simp only [mem_ofPred_eq, mem_image]
        constructor
        · rintro ⟨x, hxS, hxt⟩
          have ht : x = t := (show x = ![t] 0 from congrFun hxt 0).trans (by simp)
          exact ht ▸ hxS
        · intro htS
          refine ⟨t, htS, funext <| Fin.forall_fin_one.2 rfl⟩
      rwa [heq] at h
    let seq : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
    have hseq_inj : Function.Injective seq := fun m n hmn ↦ by
      have h1 : ((m + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := inv_injective hmn
      exact Nat.succ_inj.1 (Nat.cast_injective h1)
    have hseq_mem : ∀ n : ℕ, seq n ∈ S := fun n ↦ by
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hle1 : seq n ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
      refine ⟨⟨n, ?_⟩, inv_nonneg.2 hpos.le, hle1⟩
      simp [f, seq]
    obtain ⟨a, b, hab, hIoo⟩ :=
      hS_fupi.infinite_iff_exists_Ioo_subset.1
        (Set.infinite_of_injective_forall_mem hseq_inj hseq_mem)
    have hS_form : ∀ x ∈ S, ∃ n : ℕ, x = seq n := fun x ⟨⟨n, hn⟩, _⟩ ↦ by
      by_cases hx0 : x = 0
      · have hn0 : (n : ℝ) + 1 = 0 := by simpa [f, hx0] using hn
        exact absurd hn0 (Nat.cast_add_one_pos n).ne'
      · simp only [f, hx0, ↓reduceIte] at hn
        exact ⟨n, by dsimp only [seq]; rw [hn, inv_inv]⟩
    have hb_pos : 0 < b := by
      obtain ⟨n, hn⟩ := hS_form ((a + b) / 2) (hIoo ⟨by linarith, by linarith⟩)
      have hpos : 0 < seq n := inv_pos.2 (Nat.cast_pos.mpr (Nat.succ_pos n))
      linarith
    let c : ℝ := (max a 0 + b) / 2
    have hc_pos : 0 < c := by
      have hmax_nonneg : 0 ≤ max a 0 := le_max_right a 0
      dsimp only [c]; linarith
    have hcb : c < b := by
      have hmax_lt : max a 0 < b := max_lt hab hb_pos
      dsimp only [c]; linarith
    have hcIoo : Set.Ioo c b ⊆ S := fun x ⟨hcx, hxb⟩ ↦
      hIoo ⟨lt_of_le_of_lt (le_max_left a 0) (by dsimp only [c] at hcx; linarith), hxb⟩
    obtain ⟨N, hN⟩ := exists_nat_gt c⁻¹
    have hIoo_fin : (Set.Ioo c b).Finite := by
      refine ((Finset.range N).finite_toSet.image seq).subset fun x hx ↦ ?_
      obtain ⟨n, rfl⟩ := hS_form x (hcIoo hx)
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hlt_inv : ((n + 1 : ℕ) : ℝ) < c⁻¹ := (lt_inv_comm₀ hc_pos hn_pos).1 hx.1
      have hnN : n < N := by
        have : ((n + 1 : ℕ) : ℝ) < (N : ℝ) := hlt_inv.trans hN
        exact Nat.lt_of_succ_lt (Nat.cast_lt.1 this)
      exact ⟨n, Finset.mem_range.2 hnN, rfl⟩
    exact (Set.Ioo_infinite hcb) hIoo_fin

/-- `Remark 2.15(i)`: semialgebraic real functions on `U` are closed under sums, differences,
products, and nonvanishing quotients. -/
theorem semialgebraic_closure_add_mul {n : ℕ} {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : Real.semialgebraicOMinimalStructure.IsDefinableFun U f)
    (hg : Real.semialgebraicOMinimalStructure.IsDefinableFun U g) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun U (fun x ↦ f x + g x) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun U (fun x ↦ f x - g x) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun U (fun x ↦ f x * g x) ∧
      ((∀ x ∈ U, g x ≠ 0) →
        Real.semialgebraicOMinimalStructure.IsDefinableFun U (fun x ↦ f x / g x)) :=
  ⟨hf.add hg, hf.sub hg, hf.mul hg, fun hne ↦ hf.div hg hne⟩

/-- `Remark 2.15(ii)`: compositions of semialgebraic maps and functions are semialgebraic. -/
theorem semialgebraic_closure_comp {n k m : ℕ} {U : Set (Fin n → ℝ)} {V : Set (Fin k → ℝ)}
    {f : (Fin n → ℝ) → (Fin k → ℝ)} {g : (Fin k → ℝ) → (Fin m → ℝ)}
    (hf : Real.semialgebraicOMinimalStructure.IsDefinableMap U f)
    (hg : Real.semialgebraicOMinimalStructure.IsDefinableMap V g)
    (hUV : Set.MapsTo f U V) :
    Real.semialgebraicOMinimalStructure.IsDefinableMap U (g ∘ f) :=
  hg.comp hf hUV

/-- `Remark 2.15(iii)` (unconditional o-minimal finite-valued graph of marginal infimum):
for any `D`-definable set `S` and `D`-definable functional `h`, the finite-valued graph
`{(x, r) | ⨅ y ∈ S_x, h(x, y) = r}` is `D`-definable without assuming the infimum avoids
`⊥`. -/
theorem isDefinable_marginal_inf_graph {D : Real.OMinimalStructure} {n m : ℕ}
    {S : Set (Fin (n + m) → ℝ)} {h : (Fin (n + m) → ℝ) → EReal}
    (hS : D.IsDefinable S) (hh : VariationalAnalysis.IsDefinableEReal D h) :
    D.IsDefinable {z : Fin (n + 1) → ℝ |
      (⨅ y : {y : Fin m → ℝ // Fin.append (Fin.init z) y ∈ S},
        h (Fin.append (Fin.init z) y.1)) = (z (Fin.last n) : EReal)} := by
  let f : (Fin n → ℝ) → EReal :=
    fun x ↦ ⨅ y : {y : Fin m → ℝ // Fin.append x y ∈ S}, h (Fin.append x y.1)
  let σSy1 : Fin (n + m) → Fin ((n + 1) + (m + 1)) :=
    Fin.addCases (fun i ↦ Fin.castAdd (m + 1) i.castSucc) (fun j ↦ Fin.natAdd (n + 1) j.castSucc)
  let σhy1 : Fin ((n + m) + 1) → Fin ((n + 1) + (m + 1)) :=
    Fin.lastCases (Fin.natAdd (n + 1) (Fin.last m)) σSy1
  let ir1 : Fin ((n + 1) + (m + 1)) := Fin.castAdd (m + 1) (Fin.last n)
  let is1 : Fin ((n + 1) + (m + 1)) := Fin.natAdd (n + 1) (Fin.last m)
  have hQ1 : D.IsDefinable {z : Fin (n + 1) → ℝ | ∀ y : Fin m → ℝ, ∀ s : ℝ,
      Fin.append (Fin.init z) y ∈ S → h (Fin.append (Fin.init z) y) = (s : EReal) →
      z (Fin.last n) ≤ s} := by
    have hbody := (((hS.preimage_coord σSy1).compl).union
      (((hh.2.preimage_coord σhy1).compl).union (IsDefinable.le_coord D ir1 is1))).forall_append
    refine hbody.of_eq (Set.ext fun z ↦ ?_)
    have hσ_ys (ys : Fin (m + 1) → ℝ) :
        Fin.append z ys ∘ σSy1 = Fin.append (Fin.init z) (Fin.init ys) :=
      funext <| Fin.addCases (fun i ↦ by simp [σSy1, Fin.init]) (fun j ↦ by simp [σSy1, Fin.init])
    have h1_init (ys : Fin (m + 1) → ℝ) :
        Fin.init (Fin.append z ys ∘ σhy1) = Fin.append (Fin.init z) (Fin.init ys) :=
      funext fun k ↦ by simpa [Fin.init, σhy1] using congrFun (hσ_ys ys) k
    have h1_last (ys : Fin (m + 1) → ℝ) :
        (Fin.append z ys ∘ σhy1) (Fin.last (n + m)) = ys (Fin.last m) := by
      change Fin.append z ys (σhy1 (Fin.last (n + m))) = _
      dsimp only [σhy1]; rw [Fin.lastCases_last, Fin.append_right]
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, h1_init, h1_last, hσ_ys]
    refine ⟨fun H y s hSy hhy ↦ ?_, fun H ys ↦ ?_⟩
    · rcases H (Fin.snoc y s) with h1 | h2 | h3
      · exact (h1 (by simpa [Fin.init_snoc] using hSy)).elim
      · exact (h2 (by simpa [Fin.init_snoc] using hhy)).elim
      · rw [show Fin.append z (Fin.snoc y s) ir1 = z (Fin.last n) from Fin.append_left _ _ _,
          show Fin.append z (Fin.snoc y s) is1 = s from
            (Fin.append_right _ _ _).trans (Fin.snoc_last _ _)] at h3
        exact h3
    · rw [show Fin.append z ys ir1 = z (Fin.last n) from Fin.append_left z ys (Fin.last n),
        show Fin.append z ys is1 = ys (Fin.last m) from Fin.append_right z ys (Fin.last m)]
      by_cases hSy : Fin.append (Fin.init z) (Fin.init ys) ∈ S
      · by_cases hhy : h (Fin.append (Fin.init z) (Fin.init ys)) = (ys (Fin.last m) : EReal)
        · exact Or.inr (Or.inr (H _ _ hSy hhy))
        · exact Or.inr (Or.inl hhy)
      · exact Or.inl hSy
  let σSy2 : Fin (n + m) → Fin (((n + 1) + 1) + (m + 1)) := Fin.addCases
    (fun i ↦ Fin.castAdd (m + 1) i.castSucc.castSucc) (fun j ↦ Fin.natAdd ((n + 1) + 1) j.castSucc)
  let σhy2 : Fin ((n + m) + 1) → Fin (((n + 1) + 1) + (m + 1)) :=
    Fin.lastCases (Fin.natAdd ((n + 1) + 1) (Fin.last m)) σSy2
  let ir2 : Fin (((n + 1) + 1) + (m + 1)) := Fin.castAdd (m + 1) (Fin.last n).castSucc
  let iε2 : Fin (((n + 1) + 1) + (m + 1)) := Fin.castAdd (m + 1) (Fin.last (n + 1))
  let is2 : Fin (((n + 1) + 1) + (m + 1)) := Fin.natAdd ((n + 1) + 1) (Fin.last m)
  have hQ2 : D.IsDefinable {z : Fin (n + 1) → ℝ | ∀ ε : ℝ, 0 < ε →
      ∃ y : Fin m → ℝ, ∃ s : ℝ, Fin.append (Fin.init z) y ∈ S ∧
        h (Fin.append (Fin.init z) y) = (s : EReal) ∧ s < z (Fin.last n) + ε} := by
    have hU2 := IsDefinable.univ D (((n + 1) + 1) + (m + 1))
    have hlt2 := IsDefinable.lt_fun (IsDefinableFun.proj hU2 is2)
      ((IsDefinableFun.proj hU2 ir2).add (IsDefinableFun.proj hU2 iε2))
    have hEx :=
      ((hS.preimage_coord σSy2).inter ((hh.2.preimage_coord σhy2).inter hlt2)).exists_append
    refine (((IsDefinable.const_lt_coord D 0 (Fin.last (n + 1))).compl.union hEx).forall_snoc).of_eq
      (Set.ext fun z ↦ ?_)
    have h2_Sy (ε : ℝ) (ys : Fin (m + 1) → ℝ) :
        Fin.append (Fin.snoc z ε) ys ∘ σSy2 = Fin.append (Fin.init z) (Fin.init ys) :=
      funext <| Fin.addCases (fun i ↦ by simp [σSy2, Fin.snoc_castSucc, Fin.init])
        (fun j ↦ by simp [σSy2, Fin.init])
    have h2_init (ε : ℝ) (ys : Fin (m + 1) → ℝ) :
        Fin.init (Fin.append (Fin.snoc z ε) ys ∘ σhy2) =
          Fin.append (Fin.init z) (Fin.init ys) :=
      funext fun k ↦ by simpa [Fin.init, σhy2] using congrFun (h2_Sy ε ys) k
    have h2_last (ε : ℝ) (ys : Fin (m + 1) → ℝ) :
        (Fin.append (Fin.snoc z ε) ys ∘ σhy2) (Fin.last (n + m)) = ys (Fin.last m) := by
      change Fin.append (Fin.snoc z ε) ys (σhy2 (Fin.last (n + m))) = _
      dsimp only [σhy2]; rw [Fin.lastCases_last, Fin.append_right]
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_univ, true_and,
      Fin.snoc_last, imp_iff_not_or, h2_init, h2_last, h2_Sy]
    refine forall_congr' fun ε ↦ or_congr_right
      ⟨fun ⟨ys, h1, h2, h3⟩ ↦ ⟨Fin.init ys, ys (Fin.last m), h1, h2, by
          rw [show Fin.append (Fin.snoc z ε) ys is2 = ys (Fin.last m) from
              Fin.append_right _ _ _,
            show Fin.append (Fin.snoc z ε) ys ir2 = z (Fin.last n) from
              (Fin.append_left _ _ _).trans (Fin.snoc_castSucc _ _ _),
            show Fin.append (Fin.snoc z ε) ys iε2 = ε from
              (Fin.append_left _ _ _).trans (Fin.snoc_last _ _)] at h3
          exact h3⟩,
       fun ⟨y, s, h1, h2, h3⟩ ↦ ⟨Fin.snoc y s, by
          rw [show Fin.append (Fin.snoc z ε) (Fin.snoc y s) is2 = s from
              (Fin.append_right _ _ _).trans (Fin.snoc_last _ _),
            show Fin.append (Fin.snoc z ε) (Fin.snoc y s) ir2 = z (Fin.last n) from
              (Fin.append_left _ _ _).trans (Fin.snoc_castSucc _ _ _),
            show Fin.append (Fin.snoc z ε) (Fin.snoc y s) iε2 = ε from
              (Fin.append_left _ _ _).trans (Fin.snoc_last _ _)]
          simp only [Fin.init_snoc, Fin.snoc_last]
          exact ⟨h1, h2, h3⟩⟩⟩
  refine (hQ1.inter hQ2).of_eq (Set.ext fun z ↦ ?_)
  set x : Fin n → ℝ := Fin.init z; set r : ℝ := z (Fin.last n)
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hlb, hup⟩
    have hfx_le : f x ≤ (r : EReal) := by
      rcases eq_or_ne (f x) ⊤ with htop | htop
      · obtain ⟨y, s, hyS, hhs, _⟩ := hup 1 zero_lt_one
        have hle := hhs ▸ (iInf_le (fun y' : {y // Fin.append x y ∈ S} ↦ h (Fin.append x y'.1))
          ⟨y, hyS⟩)
        change f x ≤ (s : EReal) at hle; rw [htop] at hle
        exact (EReal.coe_ne_top s (top_le_iff.1 hle)).elim
      · rcases eq_or_ne (f x) ⊥ with hbot | hbot
        · rw [hbot]; exact bot_le
        · rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨y, s, hyS, hhs, hlt⟩ := hup ε hε
          have hle : (f x).toReal ≤ s := by
            rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot, ← hhs]
            exact iInf_le (fun y' : {y // Fin.append x y ∈ S} ↦ h (Fin.append x y'.1)) ⟨y, hyS⟩
          exact hle.trans hlt.le
    refine le_antisymm hfx_le (le_iInf fun ⟨y, hyS⟩ ↦ ?_)
    generalize hhy : h (Fin.append x y) = w; induction w with
    | bot => exact False.elim (hh.1 _ hhy)
    | top => exact le_top
    | coe s => exact EReal.coe_le_coe_iff.2 (hlb y s hyS hhy)
  · intro heq; change f x = (r : EReal) at heq
    refine ⟨fun y s hyS hhs ↦ EReal.coe_le_coe_iff.1 ?_, fun ε hε ↦ ?_⟩
    · rw [← heq, ← hhs]
      exact iInf_le (fun y' : {y // Fin.append x y ∈ S} ↦ h (Fin.append x y'.1)) ⟨y, hyS⟩
    · have hlt : f x < ((r + ε : ℝ) : EReal) := by rw [heq, EReal.coe_lt_coe_iff]; linarith
      by_contra hnone; push Not at hnone
      refine hlt.not_ge (le_iInf fun ⟨y, hyS⟩ ↦ ?_)
      generalize hhy : h (Fin.append x y) = w; induction w with
      | bot => exact False.elim (hh.1 _ hhy)
      | top => exact le_top
      | coe s => exact EReal.coe_le_coe_iff.2 (hnone y s hyS hhy)

/-- `Remark 2.15(iii)` (o-minimal marginal infimum): if `S` and `h` are `D`-definable and the
marginal infimum `f(x) := ⨅ y : {y // Fin.append x y ∈ S}, h (Fin.append x y)` never takes `⊥`,
then `f` is `D`-definable. -/
theorem isDefinableEReal_marginal_inf {D : Real.OMinimalStructure} {n m : ℕ}
    {S : Set (Fin (n + m) → ℝ)} {h : (Fin (n + m) → ℝ) → EReal}
    (hS : D.IsDefinable S) (hh : VariationalAnalysis.IsDefinableEReal D h)
    (hbot : ∀ x : Fin n → ℝ,
      (⨅ y : {y : Fin m → ℝ // Fin.append x y ∈ S}, h (Fin.append x y.1)) ≠ ⊥) :
    VariationalAnalysis.IsDefinableEReal D
      (fun x : Fin n → ℝ ↦
        ⨅ y : {y : Fin m → ℝ // Fin.append x y ∈ S}, h (Fin.append x y.1)) :=
  ⟨hbot, isDefinable_marginal_inf_graph hS hh⟩

/-- `Remark 2.15(iii)` (unconditional semialgebraic finite-valued graph of marginal infimum):
for semialgebraic `S` and `h`, the finite-valued graph `{(x, r) | ⨅ y ∈ S_x, h(x, y) = r}`
is semialgebraic without assuming the infimum avoids `⊥`. -/
theorem isSemialgebraic_marginal_inf_graph {n m : ℕ} {S : Set (Fin (n + m) → ℝ)}
    {h : (Fin (n + m) → ℝ) → EReal}
    (hS : TauCeti.IsSemialgebraic S) (hh : VariationalAnalysis.IsSemialgebraicEReal h) :
    TauCeti.IsSemialgebraic {z : Fin (n + 1) → ℝ |
      (⨅ y : {y : Fin m → ℝ // Fin.append (Fin.init z) y ∈ S},
        h (Fin.append (Fin.init z) y.1)) = (z (Fin.last n) : EReal)} :=
  Real.mem_semialgebraicOMinimalStructure_definableSets_iff.1 <|
    isDefinable_marginal_inf_graph
      (Real.mem_semialgebraicOMinimalStructure_definableSets_iff.2 hS)
      ⟨hh.1, Real.mem_semialgebraicOMinimalStructure_definableSets_iff.2 hh.2⟩

/-- `Remark 2.15(iii)`: the marginal infimum `f(x) := ⨅ y : {y // Fin.append x y ∈ S},
h (Fin.append x y)` of a semialgebraic functional `h` over a semialgebraic set `S` is
semialgebraic whenever `f x ≠ ⊥` everywhere. -/
theorem isSemialgebraic_marginal_inf {n m : ℕ} {S : Set (Fin (n + m) → ℝ)}
    {h : (Fin (n + m) → ℝ) → EReal}
    (hS : TauCeti.IsSemialgebraic S) (hh : VariationalAnalysis.IsSemialgebraicEReal h)
    (hbot : ∀ x : Fin n → ℝ,
      (⨅ y : {y : Fin m → ℝ // Fin.append x y ∈ S}, h (Fin.append x y.1)) ≠ ⊥) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin n → ℝ ↦
        ⨅ y : {y : Fin m → ℝ // Fin.append x y ∈ S}, h (Fin.append x y.1)) :=
  ⟨hbot, isSemialgebraic_marginal_inf_graph hS hh⟩

/-- `Remark 2.15` (`main.tex:445-446`, unconditional o-minimal finite-valued graph of Moreau
envelope): for any `D`-definable functional `g : EuclideanSpace ℝ (Fin n) → EReal` and `lam > 0`,
the finite-valued graph `{(x, r) | highOrderMoreauEnv g 2 lam x = r}` is `D`-definable without
assuming `highOrderMoreauEnv g 2 lam` avoids `⊥`. -/
theorem isDefinable_highOrderMoreauEnv_graph {D : Real.OMinimalStructure} {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ} (hlam : 0 < lam)
    (hg : VariationalAnalysis.IsDefinableEReal D
      (g ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)) :
    D.IsDefinable {z : Fin (n + 1) → ℝ |
      (VariationalAnalysis.highOrderMoreauEnv g 2 lam ∘
        (EuclideanSpace.equiv (Fin n) ℝ).symm) (Fin.init z) = (z (Fin.last n) : EReal)} := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let σy : Fin n → Fin (n + n) := Fin.natAdd n
  let P : MvPolynomial (Fin (n + n)) ℝ :=
    ∑ i : Fin n, (MvPolynomial.X (Fin.castAdd n i) - MvPolynomial.X (Fin.natAdd n i)) ^ 2
  have hquad : D.IsDefinableFun Set.univ (fun z : Fin (n + n) → ℝ ↦
      (∑ i : Fin n, (z (Fin.castAdd n i) - z (Fin.natAdd n i)) ^ 2) / (2 * lam)) :=
    ((IsDefinableFun.of_mvPolynomial D (IsDefinable.univ D (n + n)) P).div
      (IsDefinableFun.const (IsDefinable.univ D (n + n)) (2 * lam))
      (fun _ _ ↦ by positivity)).congr fun z _ ↦ by simp [P]
  have hh := VariationalAnalysis.isDefinableEReal_add
    (VariationalAnalysis.isDefinableEReal_preimage_coord hg σy)
    (VariationalAnalysis.isDefinableEReal_coe hquad)
  have heq : ∀ x : Fin n → ℝ,
      VariationalAnalysis.highOrderMoreauEnv g 2 lam (e x) =
        ⨅ y : {y : Fin n → ℝ // Fin.append x y ∈ (Set.univ : Set (Fin (n + n) → ℝ))},
          (g (e (Fin.append x y.1 ∘ σy)) +
            (((∑ i : Fin n, (Fin.append x y.1 (Fin.castAdd n i) -
              Fin.append x y.1 (Fin.natAdd n i)) ^ 2) / (2 * lam) : ℝ) : EReal)) := fun x ↦ by
    rw [VariationalAnalysis.highOrderMoreauEnv_eq_iInf]
    refine Equiv.iInf_congr ⟨fun z ↦ ⟨e.symm z, mem_univ _⟩, fun y ↦ e y.1,
      e.apply_symm_apply, fun y ↦ Subtype.ext (e.symm_apply_apply y.1)⟩ fun z ↦ ?_
    change g (e (Fin.append x (e.symm z) ∘ σy)) +
        (((∑ i : Fin n, (Fin.append x (e.symm z) (Fin.castAdd n i) -
          Fin.append x (e.symm z) (Fin.natAdd n i)) ^ 2) / (2 * lam) : ℝ) : EReal) =
      VariationalAnalysis.highOrderProxObj g 2 lam (e x) z
    rw [VariationalAnalysis.highOrderProxObj_apply, Real.rpow_two,
      show Fin.append x (e.symm z) ∘ σy = e.symm z from funext fun j ↦ Fin.append_right ..]
    have hnorm : ‖e x - z‖ ^ 2 = ∑ i : Fin n, (Fin.append x (e.symm z) (Fin.castAdd n i) -
        Fin.append x (e.symm z) (Fin.natAdd n i)) ^ 2 := by
      conv_lhs => rw [← e.apply_symm_apply z, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.append_left, Fin.append_right, Real.norm_eq_abs, sq_abs]; congr 1
    rw [hnorm, e.apply_symm_apply z]
  have hm := isDefinable_marginal_inf_graph (IsDefinable.univ D (n + n)) hh
  exact hm.of_eq (Set.ext fun z ↦ by
    simp only [mem_ofPred_eq, Function.comp_apply]
    change _ ↔ VariationalAnalysis.highOrderMoreauEnv g 2 lam (e (Fin.init z)) =
      (z (Fin.last n) : EReal)
    rw [heq (Fin.init z)])

/-- `Remark 2.15` (`main.tex:445-446`) in general o-minimal structures: the Euclidean Moreau
envelope `highOrderMoreauEnv g 2 lam` of a `D`-definable functional `g : EuclideanSpace ℝ (Fin n)
→ EReal` (`lam > 0`) is `D`-definable whenever it never takes `⊥`. -/
theorem isDefinableEReal_highOrderMoreauEnv {D : Real.OMinimalStructure} {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ} (hlam : 0 < lam)
    (hg : VariationalAnalysis.IsDefinableEReal D
      (g ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm))
    (hbot : ∀ x : EuclideanSpace ℝ (Fin n),
      VariationalAnalysis.highOrderMoreauEnv g 2 lam x ≠ ⊥) :
    VariationalAnalysis.IsDefinableEReal D
      (VariationalAnalysis.highOrderMoreauEnv g 2 lam ∘
        (EuclideanSpace.equiv (Fin n) ℝ).symm) :=
  ⟨fun x ↦ hbot ((EuclideanSpace.equiv (Fin n) ℝ).symm x),
    isDefinable_highOrderMoreauEnv_graph hlam hg⟩

/-- `Remark 2.15` (`main.tex:445-446`, unconditional semialgebraic finite-valued graph of Moreau
envelope): for any semialgebraic functional `g : EuclideanSpace ℝ (Fin n) → EReal` and `lam > 0`,
the finite-valued graph `{(x, r) | highOrderMoreauEnv g 2 lam x = r}` is semialgebraic without
assuming `highOrderMoreauEnv g 2 lam` avoids `⊥`. -/
theorem isSemialgebraic_highOrderMoreauEnv_graph {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ} (hlam : 0 < lam)
    (hg : VariationalAnalysis.IsSemialgebraicEReal
      (g ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)) :
    TauCeti.IsSemialgebraic {z : Fin (n + 1) → ℝ |
      (VariationalAnalysis.highOrderMoreauEnv g 2 lam ∘
        (EuclideanSpace.equiv (Fin n) ℝ).symm) (Fin.init z) = (z (Fin.last n) : EReal)} :=
  Real.mem_semialgebraicOMinimalStructure_definableSets_iff.1 <|
    isDefinable_highOrderMoreauEnv_graph hlam
      ⟨hg.1, Real.mem_semialgebraicOMinimalStructure_definableSets_iff.2 hg.2⟩

/-- `Remark 2.15` (`main.tex:445-446`): the Euclidean Moreau envelope of a semialgebraic functional
`g` (`highOrderMoreauEnv g 2 lam`) is semialgebraic whenever it never takes `⊥`. -/
theorem isSemialgebraicEReal_highOrderMoreauEnv {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ} (hlam : 0 < lam)
    (hg : VariationalAnalysis.IsSemialgebraicEReal
      (g ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm))
    (hbot : ∀ x : EuclideanSpace ℝ (Fin n),
      VariationalAnalysis.highOrderMoreauEnv g 2 lam x ≠ ⊥) :
    VariationalAnalysis.IsSemialgebraicEReal
      (VariationalAnalysis.highOrderMoreauEnv g 2 lam ∘
        (EuclideanSpace.equiv (Fin n) ℝ).symm) :=
  ⟨fun x ↦ hbot ((EuclideanSpace.equiv (Fin n) ℝ).symm x),
    isSemialgebraic_highOrderMoreauEnv_graph hlam hg⟩

/-- `Remark 2.15` (`main.tex:445-446`) for `ϱ`-weakly convex `D`-definable functionals: when
`0 < lam` and `ϱ * lam < 1`, `highOrderMoreauEnv g 2 lam` automatically avoids `⊥` and is
`D`-definable. -/
theorem isDefinableEReal_highOrderMoreauEnv_of_weaklyConvex {D : Real.OMinimalStructure}
    {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EReal} {ϱ lam : ℝ}
    (hg_wc : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1)
    (hg_def : VariationalAnalysis.IsDefinableEReal D
      (g ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)) :
    VariationalAnalysis.IsDefinableEReal D
      (VariationalAnalysis.highOrderMoreauEnv g 2 lam ∘
        (EuclideanSpace.equiv (Fin n) ℝ).symm) :=
  isDefinableEReal_highOrderMoreauEnv hlam hg_def
    (highOrderMoreauEnv_ne_bot_of_weaklyConvex hg_wc hlam hrho_lam)

/-- `Remark 2.15` (`main.tex:445-446`) for `ϱ`-weakly convex semialgebraic functionals: when
`0 < lam` and `ϱ * lam < 1`, `highOrderMoreauEnv g 2 lam` automatically avoids `⊥` and is
`IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_highOrderMoreauEnv_of_weaklyConvex {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {ϱ lam : ℝ}
    (hg_wc : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1)
    (hg_sa : VariationalAnalysis.IsSemialgebraicEReal
      (g ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)) :
    VariationalAnalysis.IsSemialgebraicEReal
      (VariationalAnalysis.highOrderMoreauEnv g 2 lam ∘
        (EuclideanSpace.equiv (Fin n) ℝ).symm) :=
  isSemialgebraicEReal_highOrderMoreauEnv hlam hg_sa
    (highOrderMoreauEnv_ne_bot_of_weaklyConvex hg_wc hlam hrho_lam)

/-- Necessity of prox-boundedness (`hbot`) in `Remark 2.15` (`main.tex:445-446`): the proper,
lower semicontinuous, semialgebraic functional `g(x) = -(x 0) ^ 4` on `EuclideanSpace ℝ (Fin 1)`
has `highOrderMoreauEnv g 2 lam x = ⊥` for all `lam > 0` and all `x`. -/
theorem counterexample_moreauEnv_semialgebraic_eq_bot :
    let g : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ (-(x 0) ^ 4 : ℝ)
    VariationalAnalysis.IsProperPotential g ∧ LowerSemicontinuous g ∧
      VariationalAnalysis.IsSemialgebraicEReal (g ∘ (EuclideanSpace.equiv (Fin 1) ℝ).symm) ∧
      ∀ (lam : ℝ), 0 < lam → ∀ x, VariationalAnalysis.highOrderMoreauEnv g 2 lam x = ⊥ := by
  intro g
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_, ?_, ?_⟩
  · exact (EReal.continuous_coe_iff.2
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).pow 4).neg).lowerSemicontinuous
  · convert VariationalAnalysis.isSemialgebraicEReal_mvPolynomial
      (-(MvPolynomial.X (0 : Fin 1) ^ 4)) using 1
    ext x; simp [g]
  · intro lam hlam x
    have hle_coe : ∀ M : ℝ, VariationalAnalysis.highOrderMoreauEnv g 2 lam x ≤ (M : EReal) := by
      intro M
      let A : ℝ := (x 0) ^ 2 / lam
      let B : ℝ := 1 / lam
      have hA : 0 ≤ A := by positivity
      have hB : 0 < B := by positivity
      let t : ℝ := max 1 (B + |M| + A + 1)
      have ht1 : 1 ≤ t := le_max_left _ _
      have ht_sq : t ≤ t ^ 2 := le_self_pow₀ ht1 two_ne_zero
      have h1_sq : 1 ≤ t ^ 2 := ht1.trans ht_sq
      have ht_ge : B + |M| + A + 1 ≤ t := le_max_right _ _
      have hBMA : B + |M| + A ≤ t ^ 2 := by linarith
      have hMA_le : |M| + A ≤ (|M| + A) * t ^ 2 :=
        le_mul_of_one_le_right (by positivity) h1_sq
      have hpow4 : B * t ^ 2 + |M| + A ≤ t ^ 4 := by
        calc B * t ^ 2 + |M| + A
            ≤ B * t ^ 2 + (|M| + A) * t ^ 2 := by linarith
          _ = (B + |M| + A) * t ^ 2 := by ring
          _ ≤ t ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hBMA (sq_nonneg t)
          _ = t ^ 4 := by ring
      have hquad_le : (x 0 - t) ^ 2 / (2 * lam) ≤ A + B * t ^ 2 := by
        have hsq : (x 0 - t) ^ 2 ≤ 2 * (x 0) ^ 2 + 2 * t ^ 2 := by
          nlinarith [sq_nonneg (x 0 + t)]
        have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 2 * lam)
        have heq : (2 * (x 0) ^ 2 + 2 * t ^ 2) / (2 * lam) = A + B * t ^ 2 := by
          dsimp only [A, B]; field_simp
        exact hdiv.trans_eq heq
      have hreal_le : -t ^ 4 + (x 0 - t) ^ 2 / (2 * lam) ≤ M := by
        have hnegM : -M ≤ |M| := neg_le_abs M
        linarith
      let y : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ t)
      have hprox : VariationalAnalysis.highOrderProxObj g 2 lam x y =
          ((-t ^ 4 + (x 0 - t) ^ 2 / (2 * lam) : ℝ) : EReal) := by
        rw [VariationalAnalysis.highOrderProxObj_apply, Real.rpow_two,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        have hy0 : y 0 = t := rfl
        have hcoord : ‖(x - y) 0‖ ^ 2 = (x 0 - t) ^ 2 := by
          rw [PiLp.sub_apply, hy0, Real.norm_eq_abs, sq_abs]
        rw [hcoord, show g y = ((-t ^ 4 : ℝ) : EReal) from rfl, ← EReal.coe_add]
      exact (VariationalAnalysis.highOrderMoreauEnv_le g 2 lam x y).trans
        (hprox ▸ EReal.coe_le_coe_iff.2 hreal_le)
    generalize hz : VariationalAnalysis.highOrderMoreauEnv g 2 lam x = w
    induction w with
    | bot => rfl
    | top =>
      have h0 := hle_coe 0
      rw [hz] at h0
      exact absurd h0 (by decide)
    | coe r =>
      have hr := hle_coe (r - 1)
      rw [hz, EReal.coe_le_coe_iff] at hr
      linarith

/-- Necessity of `hbot` in `Remark 2.15(iii)`: for the semialgebraic set `S = Set.univ` and
semialgebraic functional `h(x, y) = -(y 0) ^ 2` (which avoids `⊥`), the marginal infimum
`⨅ y ∈ S_x, h(x, y)` equals `⊥` for every `x`. -/
theorem counterexample_marginal_inf_eq_bot :
    let S : Set (Fin (1 + 1) → ℝ) := Set.univ
    let h : (Fin (1 + 1) → ℝ) → EReal := fun z ↦ (-(z 1) ^ 2 : ℝ)
    TauCeti.IsSemialgebraic S ∧ VariationalAnalysis.IsSemialgebraicEReal h ∧
      ∀ x : Fin 1 → ℝ,
        (⨅ y : {y : Fin 1 → ℝ // Fin.append x y ∈ S}, h (Fin.append x y.1)) = ⊥ := by
  intro S h
  refine ⟨TauCeti.isSemialgebraic_univ, ?_, ?_⟩
  · convert VariationalAnalysis.isSemialgebraicEReal_mvPolynomial
      (-(MvPolynomial.X (1 : Fin (1 + 1)) ^ 2)) using 1
    ext z; simp [h]
  · intro x
    have hle_coe : ∀ M : ℝ,
        (⨅ y : {y : Fin 1 → ℝ // Fin.append x y ∈ S}, h (Fin.append x y.1)) ≤ (M : EReal) := by
      intro M
      let y : Fin 1 → ℝ := fun _ ↦ |M| + 1
      have hle := iInf_le (fun y' : {y : Fin 1 → ℝ // Fin.append x y ∈ S} ↦ h (Fin.append x y'.1))
        ⟨y, mem_univ _⟩
      have hy_val : h (Fin.append x y) = ((-(|M| + 1) ^ 2 : ℝ) : EReal) := by
        dsimp only [h]
        rw [show Fin.append x y 1 = y 0 from Fin.append_right x y 0]
      have hreal : -(|M| + 1) ^ 2 ≤ M := by nlinarith [sq_nonneg (|M|), neg_le_abs M]
      exact hle.trans (hy_val ▸ EReal.coe_le_coe_iff.2 hreal)
    generalize hz : (⨅ y : {y : Fin 1 → ℝ // Fin.append x y ∈ S}, h (Fin.append x y.1)) = w
    induction w with
    | bot => rfl
    | top =>
      have h0 := hle_coe 0
      rw [hz] at h0
      exact absurd h0 (by decide)
    | coe r =>
      have hr := hle_coe (r - 1)
      rw [hz, EReal.coe_le_coe_iff] at hr
      linarith

/-- `Remark 2.15(iv)` (sets): every semialgebraic subset of `σ → ℝ` (`[Fintype σ]`) is globally
subanalytic in `Subanalytic.IsSubanalytic`. -/
theorem isSubanalytic_of_isSemialgebraic {σ : Type*} [Fintype σ] {S : Set (σ → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) : Subanalytic.IsSubanalytic S :=
  Subanalytic.IsSubanalytic.of_isSemialgebraic hS

/-- `Remark 2.15(iv)` (maps): every semialgebraic map between finite-dimensional coordinate spaces
is a globally subanalytic map in `Subanalytic.IsSubanalyticMap`. -/
theorem isSubanalyticMap_of_isSemialgebraicMap {σ τ : Type*} [Fintype σ] [Fintype τ]
    {f : (σ → ℝ) → (τ → ℝ)} (hf : TauCeti.IsSemialgebraicMap f) :
    Subanalytic.IsSubanalyticMap f :=
  Subanalytic.IsSubanalyticMap.of_isSemialgebraicMap hf

/-- `Remark 2.15(iv)` (extended-real graphs): the finite-valued graph
`{(x, r) ∈ ℝ^n × ℝ | φ x = r}` of any `VariationalAnalysis.IsSemialgebraicEReal` functional `φ`
is globally subanalytic in `Subanalytic.IsSubanalytic`. -/
theorem isSubanalytic_graph_of_isSemialgebraicEReal {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : VariationalAnalysis.IsSemialgebraicEReal φ) :
    Subanalytic.IsSubanalytic
      {z : Fin (n + 1) → ℝ | φ (Fin.init z) = (z (Fin.last n) : EReal)} :=
  Subanalytic.IsSubanalytic.of_isSemialgebraic hφ.2

/-- `Remark 2.15(iv)` (`ℝ_an` bridge for sets): every semialgebraic set is definable in
`Real.restrictedAnalyticOMinimalStructure` (`ℝ_an`). -/
theorem isDefinable_restrictedAnalytic_of_isSemialgebraic {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) :
    Real.restrictedAnalyticOMinimalStructure.IsDefinable S :=
  VariationalAnalysis.isDefinable_of_isSemialgebraic Real.restrictedAnalyticOMinimalStructure hS

/-- `Remark 2.15(iv)` (`ℝ_an` bridge for functionals): every semialgebraic extended-real functional
is definable in `Real.restrictedAnalyticOMinimalStructure` (`ℝ_an`). -/
theorem isDefinableEReal_restrictedAnalytic_of_isSemialgebraicEReal {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : VariationalAnalysis.IsSemialgebraicEReal φ) :
    VariationalAnalysis.IsDefinableEReal Real.restrictedAnalyticOMinimalStructure φ :=
  VariationalAnalysis.isDefinableEReal_of_isSemialgebraicEReal
    Real.restrictedAnalyticOMinimalStructure hφ

/-- Coordinate dual linear functional on `Fin n → ℝ` induced by `v : Fin n → ℝ`. -/
def coordDual {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

/-- Definitional unfolding of `coordDual`. -/
theorem coordDual_def {n : ℕ} (v : Fin n → ℝ) :
    coordDual v =
      ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := by
  rfl

/-- Evaluation formula for `coordDual`. -/
@[simp, grind =]
theorem coordDual_apply {n : ℕ} (v y : Fin n → ℝ) :
    coordDual v y = ∑ i : Fin n, v i * y i := by
  simp [coordDual, smul_eq_mul]

/-- Reconstruction of any continuous linear functional `ξ : (Fin n → ℝ) →L[ℝ] ℝ` as `coordDual`. -/
theorem coordDual_of_clm {n : ℕ} (ξ : (Fin n → ℝ) →L[ℝ] ℝ) :
    coordDual (fun i ↦ ξ (Pi.single i 1)) = ξ := by
  ext y; rw [coordDual_apply]
  have hdec : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hdec, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Dual operator norm `‖coordDual v‖ = ∑ i, |v i|` on `(Fin n → ℝ) →L[ℝ] ℝ`. -/
theorem norm_coordDual {n : ℕ} (v : Fin n → ℝ) : ‖coordDual v‖ = ∑ i : Fin n, |v i| := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun y ↦ ?_) ?_
  · rw [coordDual_apply, Real.norm_eq_abs, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i) (abs_nonneg _))
  · let y : Fin n → ℝ := fun i ↦ if 0 ≤ v i then 1 else -1
    have hy : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
      dsimp [y]; split_ifs <;> simp
    have hval : coordDual v y = ∑ i, |v i| := by
      rw [coordDual_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp [y]; split_ifs with h
        · rw [mul_one, abs_of_nonneg h]
        · rw [mul_neg_one, abs_of_neg (not_le.1 h)]
    calc ∑ i, |v i| = ‖coordDual v y‖ := by
          rw [hval, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      _ ≤ ‖coordDual v‖ * ‖y‖ := (coordDual v).le_opNorm y
      _ ≤ ‖coordDual v‖ := mul_le_of_le_one_right (norm_nonneg _) hy

private lemma real_le_mul_pi_norm_iff {n : ℕ} {A ε : ℝ} (hε : 0 < ε) (d : Fin n → ℝ) :
    A ≤ ε * ‖d‖ ↔ A ≤ 0 ∨ ∃ i : Fin n, A ≤ ε * d i ∨ A ≤ -(ε * d i) := by
  constructor
  · intro hle; by_cases h0 : ‖d‖ = 0
    · left; rwa [h0, mul_zero] at hle
    · right
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        exact h0 (by rw [Pi.norm_def, he]; simp)
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j ↦ ‖d j‖₊)
      have hnorm : ‖d‖ = |d i| := by rw [Pi.norm_def, hi, coe_nnNorm, Real.norm_eq_abs]
      rw [hnorm] at hle; refine ⟨i, ?_⟩
      rcases le_total 0 (d i) with hd | hd
      · left; rwa [abs_of_nonneg hd] at hle
      · right; rw [abs_of_nonpos hd] at hle; linarith
  · rintro (h0 | ⟨i, h1 | h2⟩)
    · exact h0.trans (mul_nonneg hε.le (norm_nonneg d))
    · exact h1.trans (mul_le_mul_of_nonneg_left
        ((le_abs_self (d i)).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i)) hε.le)
    · exact h2.trans (by
        have hnd : -d i ≤ ‖d‖ := (neg_le_abs (d i)).trans
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i)
        calc -(ε * d i) = ε * (-d i) := by ring
          _ ≤ ε * ‖d‖ := mul_le_mul_of_nonneg_left hnd hε.le)

/-- General o-minimal version of `Remark 2.15(v)`: the graph of the Fréchet subdifferential
`frechetSubdiff φ` of a `D`-definable functional `φ` is definable in `D`. -/
theorem isDefinable_frechetSubdiff_graph {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : VariationalAnalysis.IsDefinableEReal D φ) :
    D.IsDefinable
      {z : Fin (n + n) → ℝ | coordDual (splitRight z) ∈
        VariationalAnalysis.frechetSubdiff φ (splitLeft z)} := by
  let Gφ : Set (Fin (n + 1) → ℝ) := {z | φ (Fin.init z) = (z (Fin.last n) : EReal)}
  let N : ℕ := (((n + n) + 1) + 1) + 1
  let ix : Fin n → Fin (N + (n + 1)) :=
    fun i ↦ Fin.castAdd (n + 1) (Fin.castAdd n i).castSucc.castSucc.castSucc
  let iv : Fin n → Fin (N + (n + 1)) :=
    fun i ↦ Fin.castAdd (n + 1) (Fin.natAdd n i).castSucc.castSucc.castSucc
  let ir : Fin (N + (n + 1)) := Fin.castAdd (n + 1) (Fin.last (n + n)).castSucc.castSucc
  let iε : Fin (N + (n + 1)) := Fin.castAdd (n + 1) (Fin.last ((n + n) + 1)).castSucc
  let iδ : Fin (N + (n + 1)) := Fin.castAdd (n + 1) (Fin.last (((n + n) + 1) + 1))
  let iy : Fin n → Fin (N + (n + 1)) := fun i ↦ Fin.natAdd N i.castSucc
  let is' : Fin (N + (n + 1)) := Fin.natAdd N (Fin.last n)
  let σd : Fin ((n + n) + 1) → Fin (N + (n + 1)) := Fin.lastCases iδ (Fin.addCases iy ix)
  let H₁ : Set (Fin (N + (n + 1)) → ℝ) := {w | w ∘ σd ∈
    {u : Fin ((n + n) + 1) → ℝ |
      dist (splitLeft (Fin.init u)) (splitRight (Fin.init u)) < u (Fin.last (n + n))}}
  let H₂ : Set (Fin (N + (n + 1)) → ℝ) := {w | w ∘ Fin.natAdd N ∈ Gφ}
  let Pdiff : MvPolynomial (Fin (N + (n + 1))) ℝ := MvPolynomial.X ir +
    (∑ i : Fin n, MvPolynomial.X (iv i) * (MvPolynomial.X (iy i) - MvPolynomial.X (ix i))) -
    MvPolynomial.X is'
  let Q := {w : Fin (N + (n + 1)) → ℝ | MvPolynomial.eval w Pdiff ≤ 0} ∪ ⋃ i : Fin n,
    ({w | MvPolynomial.eval w Pdiff ≤
      MvPolynomial.eval w (MvPolynomial.X iε * (MvPolynomial.X (iy i) - MvPolynomial.X (ix i)))} ∪
     {w | MvPolynomial.eval w Pdiff ≤ MvPolynomial.eval w
      (-(MvPolynomial.X iε * (MvPolynomial.X (iy i) - MvPolynomial.X (ix i))))})
  have hBody : D.IsDefinable ((H₁ ∩ H₂)ᶜ ∪ Q) :=
    (((IsDefinable.dist_lt D n).preimage_coord σd).inter
      (hφ.2.preimage_coord (Fin.natAdd N))).compl.union
      (((IsDefinable.poly_le D Pdiff 0).of_eq (by ext w; simp)).union
        (IsDefinable.iUnion_fin fun i ↦
          (IsDefinable.poly_le D Pdiff
            (MvPolynomial.X iε * (MvPolynomial.X (iy i) - MvPolynomial.X (ix i)))).union
            (IsDefinable.poly_le D Pdiff
              (-(MvPolynomial.X iε * (MvPolynomial.X (iy i) - MvPolynomial.X (ix i)))))))
  have hL3 := ((IsDefinable.const_lt_coord D 0 (Fin.last (((n + n) + 1) + 1))).inter
    hBody.forall_append).exists_snoc
  have hL4 :=
    ((IsDefinable.const_lt_coord D 0 (Fin.last ((n + n) + 1))).compl.union hL3).forall_snoc
  let σxr : Fin (n + 1) → Fin ((n + n) + 1) :=
    Fin.lastCases (Fin.last (n + n)) (fun i ↦ (Fin.castAdd n i).castSucc)
  refine ((hφ.2.preimage_coord σxr).inter hL4).exists_snoc.of_eq (Set.ext fun z ↦ ?_)
  set x : Fin n → ℝ := splitLeft z; set v : Fin n → ℝ := splitRight z
  have hxr (r : ℝ) : Fin.snoc z r ∘ σxr = Fin.snoc x r := funext <| Fin.lastCases
    (by simp [σxr]) (fun i ↦ by simp [σxr, Fin.snoc_castSucc]; rfl)
  have hbody_iff (r ε δ : ℝ) (ys : Fin (n + 1) → ℝ) :
      Fin.append (Fin.snoc (Fin.snoc (Fin.snoc z r) ε) δ) ys ∈ (H₁ ∩ H₂)ᶜ ∪ Q ↔
      (dist (Fin.init ys) x < δ → φ (Fin.init ys) = (ys (Fin.last n) : EReal) →
        (r + (∑ i : Fin n, v i * (Fin.init ys i - x i)) - ys (Fin.last n) ≤ 0 ∨
          ∃ i : Fin n,
            r + (∑ j : Fin n, v j * (Fin.init ys j - x j)) - ys (Fin.last n) ≤
              ε * (Fin.init ys i - x i) ∨
            r + (∑ j : Fin n, v j * (Fin.init ys j - x j)) - ys (Fin.last n) ≤
              -(ε * (Fin.init ys i - x i)))) := by
    set w : Fin (N + (n + 1)) → ℝ := Fin.append (Fin.snoc (Fin.snoc (Fin.snoc z r) ε) δ) ys
    have hwx (i : Fin n) : w (ix i) = x i := by simp [w, ix, Fin.snoc_castSucc]; rfl
    have hwv (i : Fin n) : w (iv i) = v i := by
      dsimp only [w, iv]
      rw [Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    have hwy (i : Fin n) : w (iy i) = Fin.init ys i := Fin.append_right _ ys i.castSucc
    have hws : w is' = ys (Fin.last n) := Fin.append_right _ ys (Fin.last n)
    have hσd_L : splitLeft (Fin.init (w ∘ σd)) = Fin.init ys :=
      funext fun i ↦ by
        change w (σd (Fin.castAdd n i).castSucc) = _
        dsimp only [σd]; rw [Fin.lastCases_castSucc, Fin.addCases_left, hwy]
    have hσd_R : splitRight (Fin.init (w ∘ σd)) = x :=
      funext fun i ↦ by
        change w (σd (Fin.natAdd n i).castSucc) = _
        dsimp only [σd]; rw [Fin.lastCases_castSucc, Fin.addCases_right, hwx]
    have hσd_last : (w ∘ σd) (Fin.last (n + n)) = δ := by
      change w (σd (Fin.last (n + n))) = _
      dsimp only [σd]; rw [Fin.lastCases_last]; simp [w, iδ]
    have hP : MvPolynomial.eval w Pdiff =
        r + (∑ i : Fin n, v i * (Fin.init ys i - x i)) - ys (Fin.last n) := by
      simp only [Pdiff, map_sub, map_add, map_sum, map_mul, MvPolynomial.eval_X,
        show w ir = r by simp [w, ir, Fin.snoc_castSucc], hwv, hwy, hwx, hws]
    have hH₁ : w ∈ H₁ ↔ dist (Fin.init ys) x < δ := by
      change dist (splitLeft (Fin.init (w ∘ σd))) (splitRight (Fin.init (w ∘ σd))) <
        (w ∘ σd) (Fin.last (n + n)) ↔ _; rw [hσd_L, hσd_R, hσd_last]
    have hH₂ : w ∈ H₂ ↔ φ (Fin.init ys) = (ys (Fin.last n) : EReal) := by
      change w ∘ Fin.natAdd N ∈ Gφ ↔ _
      rw [show w ∘ Fin.natAdd N = ys from funext fun k ↦ Fin.append_right _ _ _]; rfl
    have hQ_iff : w ∈ Q ↔
        (r + (∑ i : Fin n, v i * (Fin.init ys i - x i)) - ys (Fin.last n) ≤ 0 ∨
          ∃ i : Fin n,
            r + (∑ j : Fin n, v j * (Fin.init ys j - x j)) - ys (Fin.last n) ≤
              ε * (Fin.init ys i - x i) ∨
            r + (∑ j : Fin n, v j * (Fin.init ys j - x j)) - ys (Fin.last n) ≤
              -(ε * (Fin.init ys i - x i))) := by
      dsimp only [Q]
      simp only [mem_union, mem_iUnion, mem_ofPred_eq, hP, map_neg, map_mul, map_sub,
        MvPolynomial.eval_X, show w iε = ε by simp [w, iε, Fin.snoc_castSucc], hwy, hwx]
    rw [mem_union, mem_compl_iff, mem_inter_iff, hH₁, hH₂, hQ_iff]
    exact ⟨fun h ha hb ↦ h.elim (fun hab ↦ False.elim (hab ⟨ha, hb⟩)) id,
      fun h ↦ (em (dist (Fin.init ys) x < δ ∧
        φ (Fin.init ys) = (ys (Fin.last n) : EReal))).elim
        (fun hab ↦ Or.inr (h hab.1 hab.2)) Or.inl⟩
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, Fin.snoc_last,
    hxr, Fin.init_snoc, not_lt, VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos]
  refine ⟨fun ⟨r, hφx, hall⟩ ↦ ⟨hφ.1 x, by rw [hφx]; exact EReal.coe_ne_top r, fun ε hε ↦ ?_⟩,
    fun ⟨hbot, htop, hall⟩ ↦ ⟨(φ x).toReal, (EReal.coe_toReal htop hbot).symm, fun ε ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hys⟩ := (hall ε).resolve_left hε.not_ge
    refine ⟨δ, hδ, fun y hy_norm ↦ ?_⟩
    generalize hφy : φ y = zy; induction zy with
    | bot => exact False.elim (hφ.1 y hφy)
    | top => exact le_top
    | coe s =>
      have hstep := (hbody_iff r ε δ (Fin.snoc y s)).1 (hys (Fin.snoc y s))
      rw [Fin.init_snoc, Fin.snoc_last] at hstep
      have hle := (real_le_mul_pi_norm_iff hε (y - x)).2
        (hstep (by simpa [dist_eq_norm] using hy_norm) hφy)
      rw [hφx, EReal.toReal_coe, EReal.coe_le_coe_iff, coordDual_apply]
      change r + (∑ i : Fin n, v i * (y i - x i)) - ε * ‖y - x‖ ≤ s; linarith
  · by_cases hε : 0 < ε
    · right; obtain ⟨δ, hδ, hball⟩ := hall ε hε
      refine ⟨δ, hδ, fun ys ↦ (hbody_iff (φ x).toReal ε δ ys).2 fun hdist hφy ↦ ?_⟩
      have hineq := hball (Fin.init ys) (by simpa [dist_eq_norm] using hdist)
      rw [hφy, EReal.coe_le_coe_iff, coordDual_apply] at hineq
      exact (real_le_mul_pi_norm_iff hε (Fin.init ys - x)).1 (by
        change (φ x).toReal + (∑ i : Fin n, v i * (Fin.init ys i - x i)) -
          ε * ‖Fin.init ys - x‖ ≤ ys (Fin.last n) at hineq; linarith)
    · exact Or.inl (not_lt.1 hε)

/-- General o-minimal version of `Remark 2.15(v)`: the graph of the limiting subdifferential
`limitingSubdiff φ` of a `D`-definable functional `φ` is definable in `D`. -/
theorem isDefinable_limitingSubdiff_graph {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : VariationalAnalysis.IsDefinableEReal D φ) :
    D.IsDefinable
      {z : Fin (n + n) → ℝ | coordDual (splitRight z) ∈
        VariationalAnalysis.limitingSubdiff φ (splitLeft z)} := by
  let GF : Set (Fin (n + n) → ℝ) :=
    {z | coordDual (splitRight z) ∈ VariationalAnalysis.frechetSubdiff φ (splitLeft z)}
  have hGF : D.IsDefinable GF := isDefinable_frechetSubdiff_graph hφ
  let Gφ : Set (Fin (n + 1) → ℝ) := {z | φ (Fin.init z) = (z (Fin.last n) : EReal)}
  let M : ℕ := ((n + n) + 1) + 1; let K : ℕ := M + ((n + n) + 1)
  let ix : Fin n → Fin K := fun i ↦ Fin.castAdd ((n + n) + 1) (Fin.castAdd n i).castSucc.castSucc
  let iv : Fin n → Fin K := fun i ↦ Fin.castAdd ((n + n) + 1) (Fin.natAdd n i).castSucc.castSucc
  let ir : Fin K := Fin.castAdd ((n + n) + 1) (Fin.last (n + n)).castSucc
  let iδ : Fin K := Fin.castAdd ((n + n) + 1) (Fin.last ((n + n) + 1))
  let iy : Fin n → Fin K := fun i ↦ Fin.natAdd M (Fin.castAdd 1 (Fin.castAdd n i))
  let iv' : Fin n → Fin K := fun i ↦ Fin.natAdd M (Fin.castAdd 1 (Fin.natAdd n i))
  let is' : Fin K := Fin.natAdd M (Fin.last (n + n))
  let σdyx : Fin ((n + n) + 1) → Fin K := Fin.lastCases iδ (Fin.addCases iy ix)
  let σdvv : Fin ((n + n) + 1) → Fin K := Fin.lastCases iδ (Fin.addCases iv' iv)
  let σφy : Fin (n + 1) → Fin K := Fin.lastCases is' iy
  let σFyv : Fin (n + n) → Fin K := Fin.addCases iy iv'
  let hU := IsDefinable.univ D K
  have hsr_lt := IsDefinable.lt_fun
    (((IsDefinableFun.proj hU is').sub (IsDefinableFun.proj hU ir)).abs)
    (IsDefinableFun.proj hU iδ)
  let DL : Set (Fin ((n + n) + 1) → ℝ) :=
    {u | dist (splitLeft (Fin.init u)) (splitRight (Fin.init u)) < u (Fin.last (n + n))}
  let BodySet : Set (Fin K → ℝ) := {w | w ∘ σdyx ∈ DL} ∩ ({w | w ∘ σdvv ∈ DL} ∩
    ({w | w ∘ σφy ∈ Gφ} ∩ ({w | w ∈ Set.univ ∧ |w is' - w ir| < w iδ} ∩ {w | w ∘ σFyv ∈ GF})))
  have hBody : D.IsDefinable BodySet := ((IsDefinable.dist_lt D n).preimage_coord σdyx).inter
    (((IsDefinable.dist_lt D n).preimage_coord σdvv).inter
      ((hφ.2.preimage_coord σφy).inter (hsr_lt.inter (hGF.preimage_coord σFyv))))
  have hForall := ((IsDefinable.const_lt_coord D 0 (Fin.last ((n + n) + 1))).compl.union
    hBody.exists_append).forall_snoc
  let σxr : Fin (n + 1) → Fin ((n + n) + 1) :=
    Fin.lastCases (Fin.last (n + n)) (fun i ↦ (Fin.castAdd n i).castSucc)
  refine ((hφ.2.preimage_coord σxr).inter hForall).exists_snoc.of_eq (Set.ext fun z ↦ ?_)
  set x : Fin n → ℝ := splitLeft z; set v : Fin n → ℝ := splitRight z
  have hxr (r : ℝ) : Fin.snoc z r ∘ σxr = Fin.snoc x r := funext <| Fin.lastCases
    (by simp [σxr]) (fun i ↦ by simp [σxr, Fin.snoc_castSucc]; rfl)
  have hbody_iff (r δ : ℝ) (yvs : Fin ((n + n) + 1) → ℝ) :
      Fin.append (Fin.snoc (Fin.snoc z r) δ) yvs ∈ BodySet ↔
      (dist (splitLeft (Fin.init yvs)) x < δ ∧ dist (splitRight (Fin.init yvs)) v < δ ∧
        φ (splitLeft (Fin.init yvs)) = (yvs (Fin.last (n + n)) : EReal) ∧
        |yvs (Fin.last (n + n)) - r| < δ ∧
        coordDual (splitRight (Fin.init yvs)) ∈
          VariationalAnalysis.frechetSubdiff φ (splitLeft (Fin.init yvs))) := by
    set w := Fin.append (Fin.snoc (Fin.snoc z r) δ) yvs
    have hwy (i : Fin n) : w (iy i) = splitLeft (Fin.init yvs) i := by
      dsimp only [w, iy]; rw [Fin.append_right]; rfl
    have hwv' (i : Fin n) : w (iv' i) = splitRight (Fin.init yvs) i := by
      dsimp only [w, iv']; rw [Fin.append_right]; rfl
    have hwx (i : Fin n) : w (ix i) = x i := by simp [w, ix, Fin.snoc_castSucc]; rfl
    have hwv (i : Fin n) : w (iv i) = v i := by
      dsimp only [w, iv]; rw [Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    have hws : w is' = yvs (Fin.last (n + n)) := Fin.append_right _ _ _
    have hwr : w ir = r := by simp [w, ir, Fin.snoc_castSucc]
    have hwδ : w iδ = δ := by simp [w, iδ]
    have h1L : splitLeft (Fin.init (w ∘ σdyx)) = splitLeft (Fin.init yvs) :=
      funext fun i ↦ by
        change w (σdyx (Fin.castAdd n i).castSucc) = _
        dsimp only [σdyx]; rw [Fin.lastCases_castSucc, Fin.addCases_left, hwy]
    have h1R : splitRight (Fin.init (w ∘ σdyx)) = x :=
      funext fun i ↦ by
        change w (σdyx (Fin.natAdd n i).castSucc) = _
        dsimp only [σdyx]; rw [Fin.lastCases_castSucc, Fin.addCases_right, hwx]
    have h1d : (w ∘ σdyx) (Fin.last (n + n)) = δ := by
      change w (σdyx (Fin.last (n + n))) = _
      dsimp only [σdyx]; rw [Fin.lastCases_last, hwδ]
    have h2L : splitLeft (Fin.init (w ∘ σdvv)) = splitRight (Fin.init yvs) :=
      funext fun i ↦ by
        change w (σdvv (Fin.castAdd n i).castSucc) = _
        dsimp only [σdvv]; rw [Fin.lastCases_castSucc, Fin.addCases_left, hwv']
    have h2R : splitRight (Fin.init (w ∘ σdvv)) = v :=
      funext fun i ↦ by
        change w (σdvv (Fin.natAdd n i).castSucc) = _
        dsimp only [σdvv]; rw [Fin.lastCases_castSucc, Fin.addCases_right, hwv]
    have h2d : (w ∘ σdvv) (Fin.last (n + n)) = δ := by
      change w (σdvv (Fin.last (n + n))) = _
      dsimp only [σdvv]; rw [Fin.lastCases_last, hwδ]
    have h3L : Fin.init (w ∘ σφy) = splitLeft (Fin.init yvs) :=
      funext fun i ↦ by
        change w (σφy i.castSucc) = _
        dsimp only [σφy]; rw [Fin.lastCases_castSucc, hwy]
    have h3s : (w ∘ σφy) (Fin.last n) = yvs (Fin.last (n + n)) := by
      change w (σφy (Fin.last n)) = _
      dsimp only [σφy]; rw [Fin.lastCases_last, hws]
    have h4L : splitLeft (w ∘ σFyv) = splitLeft (Fin.init yvs) :=
      funext fun i ↦ by
        change w (σFyv (Fin.castAdd n i)) = _
        dsimp only [σFyv]; rw [Fin.addCases_left, hwy]
    have h4R : splitRight (w ∘ σFyv) = splitRight (Fin.init yvs) :=
      funext fun i ↦ by
        change w (σFyv (Fin.natAdd n i)) = _
        dsimp only [σFyv]; rw [Fin.addCases_right, hwv']
    change (w ∘ σdyx ∈ DL ∧ w ∘ σdvv ∈ DL ∧ w ∘ σφy ∈ Gφ ∧
      (w ∈ Set.univ ∧ |w is' - w ir| < w iδ) ∧ w ∘ σFyv ∈ GF) ↔ _
    simp only [DL, GF, Gφ, mem_ofPred_eq, mem_univ, true_and, h1L, h1R, h1d, h2L, h2R, h2d,
      h3L, h3s, h4L, h4R, hws, hwr, hwδ]
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, Fin.snoc_last,
    hxr, Fin.init_snoc, not_lt, VariationalAnalysis.mem_limitingSubdiff_iff]
  constructor
  · rintro ⟨r, hφx, hall⟩
    have hstep (k : ℕ) : ∃ y v' : Fin n → ℝ, ∃ s : ℝ, dist y x < (1 : ℝ) / (k + 1) ∧
        dist v' v < (1 : ℝ) / (k + 1) ∧ φ y = (s : EReal) ∧ |s - r| < (1 : ℝ) / (k + 1) ∧
        coordDual v' ∈ VariationalAnalysis.frechetSubdiff φ y := by
      obtain ⟨yvs, hyvs⟩ := (hall (1 / (k + 1))).resolve_left (not_le_of_gt (by positivity))
      exact ⟨_, _, _, (hbody_iff r (1 / (k + 1)) yvs).1 hyvs⟩
    choose u v' s hu hv' hs_eq hs_dist hmem using hstep
    have hinv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine ⟨fun h ↦ by rw [h] at hφx; exact EReal.bot_ne_coe _ hφx,
      fun h ↦ by rw [h] at hφx; exact EReal.top_ne_coe _ hφx, u, fun k ↦ coordDual (v' k), hmem,
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hu k).le)
        hinv0),
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ by
        rw [hs_eq k, EReal.toReal_coe, hφx, EReal.toReal_coe, Real.dist_eq]; exact (hs_dist k).le)
        hinv0),
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hinv0.const_mul (n : ℝ)))⟩
    rw [dist_eq_norm, show coordDual (v' k) - coordDual v = coordDual (v' k - v) by
      ext y; simp [coordDual_apply, sub_mul], norm_coordDual]
    calc ∑ i : Fin n, |v' k i - v i|
        ≤ ∑ _i : Fin n, (1 : ℝ) / (k + 1) := Finset.sum_le_sum fun i _ ↦
          ((Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist (v' k) v i)).trans (hv' k).le
      _ = (n : ℝ) * ((1 : ℝ) / (k + 1)) := by simp [nsmul_eq_mul]
  · rintro ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
    refine ⟨(φ x).toReal, (EReal.coe_toReal htop hbot).symm, fun δ ↦ ?_⟩
    by_cases hδ : 0 < δ
    · right
      have hv'_lim : Tendsto (fun k i ↦ η k (Pi.single i 1)) atTop (𝓝 v) :=
        tendsto_pi_nhds.2 fun i ↦ by
          have hev := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.tendsto _
            |>.comp hη
          change Tendsto (fun k ↦ η k (Pi.single i 1)) atTop
            (𝓝 (coordDual (splitRight z) (Pi.single i 1))) at hev
          rwa [show coordDual (splitRight z) (Pi.single i 1) = v i by
            rw [coordDual_apply]; simp [Pi.single_apply, v]] at hev
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 hu δ hδ
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 hv'_lim δ hδ
      obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.1 hval δ hδ
      let K : ℕ := max K₁ (max K₂ K₃); let vk : Fin n → ℝ := fun i ↦ η K (Pi.single i 1)
      let yvs : Fin ((n + n) + 1) → ℝ := Fin.snoc (Fin.append (u K) vk) (φ (u K)).toReal
      refine ⟨yvs, (hbody_iff (φ x).toReal δ yvs).2 ?_⟩
      rw [show splitLeft (Fin.init yvs) = u K by simp [yvs],
        show splitRight (Fin.init yvs) = vk by simp [yvs],
        show yvs (Fin.last (n + n)) = (φ (u K)).toReal from Fin.snoc_last _ _]
      exact ⟨hK₁ K (le_max_left _ _), hK₂ K ((le_max_left _ _).trans (le_max_right _ _)),
        (EReal.coe_toReal (hmem K).2.1 (hmem K).1).symm,
        by simpa only [Real.dist_eq] using hK₃ K ((le_max_right _ _).trans (le_max_right _ _)),
        by rw [coordDual_of_clm (η K)]; exact hmem K⟩
    · exact Or.inl (not_lt.1 hδ)

/-- `Remark 2.15(v)` (Fréchet subdifferential): the graph of `frechetSubdiff φ` for a
semialgebraic functional `φ` is semialgebraic. -/
theorem isSemialgebraic_frechetSubdiff_graph {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : VariationalAnalysis.IsSemialgebraicEReal φ) :
    TauCeti.IsSemialgebraic
      {z : Fin (n + n) → ℝ | coordDual (splitRight z) ∈
        VariationalAnalysis.frechetSubdiff φ (splitLeft z)} :=
  Real.mem_semialgebraicOMinimalStructure_definableSets_iff.1
    (isDefinable_frechetSubdiff_graph
      ⟨hφ.1, Real.mem_semialgebraicOMinimalStructure_definableSets_iff.2 hφ.2⟩)

/-- `Remark 2.15(v)` (limiting subdifferential): the graph of `limitingSubdiff φ` for a
semialgebraic functional `φ` is semialgebraic. -/
theorem isSemialgebraic_limitingSubdiff_graph {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : VariationalAnalysis.IsSemialgebraicEReal φ) :
    TauCeti.IsSemialgebraic
      {z : Fin (n + n) → ℝ | coordDual (splitRight z) ∈
        VariationalAnalysis.limitingSubdiff φ (splitLeft z)} :=
  Real.mem_semialgebraicOMinimalStructure_definableSets_iff.1
    (isDefinable_limitingSubdiff_graph
      ⟨hφ.1, Real.mem_semialgebraicOMinimalStructure_definableSets_iff.2 hφ.2⟩)

private lemma innerSL_comp_euclideanSpace_symm {n : ℕ} (v : Fin n → ℝ) :
    (innerSL ℝ ((EuclideanSpace.equiv (Fin n) ℝ).symm v)).comp
        ((EuclideanSpace.equiv (Fin n) ℝ).symm :
          (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) = coordDual v := by
  ext y
  change ⟪(EuclideanSpace.equiv (Fin n) ℝ).symm v,
      (EuclideanSpace.equiv (Fin n) ℝ).symm y⟫_ℝ = coordDual v y
  rw [PiLp.inner_apply, coordDual_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- `Remark 2.15(v)` on `EuclideanSpace ℝ (Fin n)` (`innerFrechetSubdiff`): the coordinate graph
of `innerFrechetSubdiff φ` for a semialgebraic functional `φ` is semialgebraic. -/
theorem isSemialgebraic_innerFrechetSubdiff_graph {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hφ : VariationalAnalysis.IsSemialgebraicEReal
      (φ ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)) :
    TauCeti.IsSemialgebraic
      {z : Fin (n + n) → ℝ | (EuclideanSpace.equiv (Fin n) ℝ).symm (splitRight z) ∈
        VariationalAnalysis.innerFrechetSubdiff φ
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (splitLeft z))} := by
  convert isSemialgebraic_frechetSubdiff_graph hφ using 1
  ext z
  simp only [mem_ofPred_eq, VariationalAnalysis.mem_innerFrechetSubdiff_iff]
  rw [← innerSL_comp_euclideanSpace_symm (splitRight z),
    VariationalAnalysis.mem_frechetSubdiff_comp_continuousLinearEquiv
      ((EuclideanSpace.equiv (Fin n) ℝ).symm)]

/-- `Remark 2.15(v)` on `EuclideanSpace ℝ (Fin n)` (`innerLimitingSubdiff`): the coordinate graph
of `innerLimitingSubdiff φ` for a semialgebraic functional `φ` is semialgebraic. -/
theorem isSemialgebraic_innerLimitingSubdiff_graph {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hφ : VariationalAnalysis.IsSemialgebraicEReal
      (φ ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)) :
    TauCeti.IsSemialgebraic
      {z : Fin (n + n) → ℝ | (EuclideanSpace.equiv (Fin n) ℝ).symm (splitRight z) ∈
        VariationalAnalysis.innerLimitingSubdiff φ
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (splitLeft z))} := by
  convert isSemialgebraic_limitingSubdiff_graph hφ using 1
  ext z
  simp only [mem_ofPred_eq, VariationalAnalysis.mem_innerLimitingSubdiff_iff]
  rw [← innerSL_comp_euclideanSpace_symm (splitRight z),
    VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv
      ((EuclideanSpace.equiv (Fin n) ℝ).symm)]

end TameClosure

end Papers.arxiv_2307_15596
