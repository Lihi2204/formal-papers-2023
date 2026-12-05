module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman Güven Aksoy, Daniel Akech Thiong,
   "Equality in Degrees of Compactness: Schauder's Theorem and s-numbers", arXiv:2306.03629,
   https://arxiv.org/abs/2306.03629. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03629.Defs
public import PaperLib.Analysis.OperatorIdeal.LiftingExtension
public import PaperLib.Analysis.OperatorIdeal.SymmApproximation
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Operator.SNumbers.Approximation

import PaperLib.Analysis.Normed.InjectiveBanach.GoodnerKelley
import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Duality
import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.KolmogorovCalculus
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity
import TauCeti.Analysis.Normed.Module.Dual.Quotient
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Sections 1–2 and Refined Schauder Theorem for arXiv:2306.03629

Formalization of Sections 1–2 (`main.tex:118-310`) and Proposition 3.10 (`main.tex:592-596`) of
Aksoy and Thiong (`arXiv:2306.03629`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), including `runde_compact_iff_quotient`, the full Hasumi–Seever
duality characterization `hasMetricLiftingProperty_strongDual_iff_finiteDimensional`
(`[CompleteSpace Y]` is essential because the incomplete subspace `c₀₀ ⊆ c₀` has MEP while
`(c₀₀)* ≃ ℓ₁` has MLP), and all `s`-number duality results.
-/

public section

open Filter PaperLib Topology
open scoped NNReal ZeroAtInfty

namespace Papers.arxiv_2306_03629
open ContinuousLinearMap (precomp opNorm_le_bound opNorm_comp_le opNNNorm_le_bound norm_precomp
  norm_precomp_le)
open NormedSpace (HasMetricLiftingProperty HasMetricExtensionProperty inclusionInDoubleDualLi
  hasMetricLiftingProperty_iff hasMetricExtensionProperty_iff)

universe u v w

private lemma card_le_sub_one_of_lt {c : Cardinal} {n : ℕ} (hc : c < n) : c ≤ ↑(n - 1) := by
  obtain ⟨k, rfl⟩ := Cardinal.lt_aleph0.mp (hc.trans Cardinal.natCast_lt_aleph0)
  exact_mod_cast Nat.le_sub_one_of_lt (Nat.cast_lt.mp hc)
private lemma finiteDim_of_rank_le {𝕜 : Type*} [DivisionRing 𝕜] {M : Type*} [AddCommGroup M]
    [Module 𝕜 M] {n : ℕ} (h : Module.rank 𝕜 M ≤ n) : FiniteDimensional 𝕜 M :=
  Module.rank_lt_aleph0_iff.mp (h.trans_lt Cardinal.natCast_lt_aleph0)

section SFunctions
variable {𝕜 : Type u} [RCLike 𝕜]

/-- Every index-additive strict `s`-number sequence induces a `1`-indexed `s`-function. -/
theorem isOneIndexedSFunction_of_strict {s : TauCeti.SNumbers.SNumberFamily 𝕜}
    (hs : TauCeti.SNumbers.IsStrictSNumberSequence s)
    (hadd : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
      [NormedSpace 𝕜 Y] (S T : X →L[𝕜] Y) (m n : ℕ), s (S + T) (m + n) ≤ s S m + s T n) :
    IsOneIndexedSFunction 𝕜 (fun T n ↦ s T (n - 1)) where
  norm_one T := hs.norm T
  antitone_pos T _ _ _ hmn := hs.antitone T (Nat.sub_le_sub_right hmn 1)
  add_le S T m n _ _ := (show m + n - 1 - 1 = (m - 1) + (n - 1) by omega) ▸ hadd S T _ _
  comp_comp_le R T K _ _ := hs.comp_le R T K _
  eq_zero_of_rank_lt _ hrank := hs.eq_zero_of_rank_le (card_le_sub_one_of_lt hrank)
  id_euclidean n hn := hs.normalize_of_lt_rank (X := EuclideanSpace 𝕜 (Fin n)) (n - 1) <| by
    rw [(WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)).rank_eq, rank_fin_fun]
    exact_mod_cast Nat.sub_lt hn zero_lt_one

/-- Continuity in operator norm for any `1`-indexed `s`-function. -/
theorem IsOneIndexedSFunction.abs_sub_le {s : TauCeti.SNumbers.SNumberFamily 𝕜}
    (hs : IsOneIndexedSFunction 𝕜 s) {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (S T : X →L[𝕜] Y) {n : ℕ} (hn : 1 ≤ n) :
    |(s S n : ℝ) - s T n| ≤ ‖S - T‖ :=
  have key (A B : X →L[𝕜] Y) : (s A n : ℝ) ≤ s B n + ‖A - B‖ := by
    have h := hs.add_le B (A - B) hn le_rfl
    rw [add_sub_cancel, Nat.add_sub_cancel, hs.norm_one] at h; exact_mod_cast h
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (key S T), sub_le_iff_le_add'.mpr (norm_sub_rev T S ▸ key T S)⟩

/-- Every `1`-indexed `s`-function is bounded above by the approximation numbers. -/
theorem IsOneIndexedSFunction.le_singularValue {s : TauCeti.SNumbers.SNumberFamily 𝕜}
    (hs : IsOneIndexedSFunction 𝕜 s) {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) {n : ℕ} (hn : 1 ≤ n) :
    s T n ≤ T.singularValue (n - 1) :=
  ContinuousLinearMap.le_singularValue_iff.mpr fun L hL ↦ by
    have h := hs.add_le L (T - L) hn le_rfl
    rwa [add_sub_cancel, Nat.add_sub_cancel, hs.eq_zero_of_rank_lt hn
      (hL.trans_lt (Nat.cast_lt.mpr (Nat.sub_lt hn zero_lt_one))), hs.norm_one, zero_add] at h

/-- `TauCeti.SNumbers.approximation` is a strict `s`-number sequence. -/
theorem isStrictSNumberSequence_approximation :
    TauCeti.SNumbers.IsStrictSNumberSequence (TauCeti.SNumbers.approximation (𝕜 := 𝕜)) :=
  TauCeti.SNumbers.isStrictSNumberSequence_approximation
/-- `TauCeti.SNumbers.kolmogorov` is a strict `s`-number sequence. -/
theorem isStrictSNumberSequence_kolmogorov :
    TauCeti.SNumbers.IsStrictSNumberSequence (TauCeti.SNumbers.kolmogorov (𝕜 := 𝕜)) :=
  TauCeti.SNumbers.isStrictSNumberSequence_kolmogorov
/-- `TauCeti.SNumbers.gelfand` is a strict `s`-number sequence. -/
theorem isStrictSNumberSequence_gelfand :
    TauCeti.SNumbers.IsStrictSNumberSequence (TauCeti.SNumbers.gelfand (𝕜 := 𝕜)) :=
  TauCeti.SNumbers.isStrictSNumberSequence_gelfand
/-- `ContinuousLinearMap.symmApproxSNumberFamily` is a strict `s`-number sequence. -/
theorem isStrictSNumberSequence_symmApprox : TauCeti.SNumbers.IsStrictSNumberSequence
    (ContinuousLinearMap.symmApproxSNumberFamily (𝕜 := 𝕜)) :=
  ContinuousLinearMap.isStrictSNumberSequence_symmApprox

private lemma isOneIndexedSFunction_of_strict_eq {s₁ s₂ : TauCeti.SNumbers.SNumberFamily 𝕜}
    (hs : TauCeti.SNumbers.IsStrictSNumberSequence s₁)
    (heq : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
      [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) (n : ℕ), s₁ T n = s₂ T n)
    (hadd : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
      [NormedSpace 𝕜 Y] (S T : X →L[𝕜] Y) (m n : ℕ), s₂ (S + T) (m + n) ≤ s₂ S m + s₂ T n) :
    IsOneIndexedSFunction 𝕜 (fun T n ↦ s₂ T (n - 1)) :=
  isOneIndexedSFunction_of_strict
    ((by funext X Y _ _ _ _ T n; exact heq T n : @s₁ = @s₂) ▸ hs) hadd

/-- `1`-indexed approximation numbers satisfy `IsOneIndexedSFunction`. -/
theorem isOneIndexedSFunction_singularValue :
    IsOneIndexedSFunction 𝕜 (fun T n ↦ T.singularValue (n - 1)) :=
  isOneIndexedSFunction_of_strict_eq isStrictSNumberSequence_approximation
    (fun T n ↦ TauCeti.SNumbers.approximation_apply T n)
    fun S T m n ↦ S.singularValue_add_index_le T m n
/-- `1`-indexed Kolmogorov numbers satisfy `IsOneIndexedSFunction`. -/
theorem isOneIndexedSFunction_kolmogorov :
    IsOneIndexedSFunction 𝕜 (fun T n ↦ T.kolmogorovNumber (n - 1)) :=
  isOneIndexedSFunction_of_strict_eq isStrictSNumberSequence_kolmogorov
    (fun T n ↦ TauCeti.SNumbers.kolmogorov_apply T n)
    fun S T m n ↦ S.kolmogorovNumber_add_index_le T m n
/-- `1`-indexed Gelfand numbers satisfy `IsOneIndexedSFunction`. -/
theorem isOneIndexedSFunction_gelfand :
    IsOneIndexedSFunction 𝕜 (fun T n ↦ T.gelfandNumber (n - 1)) :=
  isOneIndexedSFunction_of_strict_eq isStrictSNumberSequence_gelfand
    (fun T n ↦ TauCeti.SNumbers.gelfand_apply T n)
    fun S T m n ↦ S.gelfandNumber_add_index_le T m n

/-- `1`-indexed symmetrized approximation numbers satisfy `IsOneIndexedSFunction`. -/
theorem isOneIndexedSFunction_symmApprox :
    IsOneIndexedSFunction 𝕜 (fun T n ↦ T.symmApproxNumber (n - 1)) where
  norm_one T := T.symmApproxNumber_zero
  antitone_pos T _ _ _ hmn := T.antitone_symmApproxNumber (Nat.sub_le_sub_right hmn 1)
  add_le S T m n _ _ := (show m + n - 1 - 1 = (m - 1) + (n - 1) by omega) ▸
    S.symmApproxNumber_add_index_le T (m - 1) (n - 1)
  comp_comp_le R T K _ _ := ContinuousLinearMap.symmApproxNumber_comp_comp_le R T K _
  eq_zero_of_rank_lt _ hrank :=
    ContinuousLinearMap.symmApproxNumber_eq_zero_of_rank_le (card_le_sub_one_of_lt hrank)
  id_euclidean n hn := by
    rw [ContinuousLinearMap.symmApproxNumber_id, (WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)).rank_eq,
      rank_fin_fun]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (Nat.cast_lt.mpr (Nat.sub_lt hn zero_lt_one)))
end SFunctions

section Characterization
variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- `aₙ(T) → 0` if and only if `T` is the operator-norm limit of finite-rank operators. -/
theorem tendsto_singularValue_nhds_zero_iff (T : E →L[𝕜] F) :
    Tendsto T.singularValue atTop (nhds 0) ↔
      ∃ R : ℕ → E →L[𝕜] F, (∀ n, (R n).rank ≤ n) ∧ Tendsto R atTop (nhds T) :=
  ContinuousLinearMap.tendsto_singularValue_nhds_zero_iff

/-- Equivalence between `gelfandSeminormNumber T n` and `T.gelfandNumber (n - 1)` for `1 ≤ n`. -/
theorem gelfandSeminormNumber_eq_gelfandNumber (T : E →L[𝕜] F) {n : ℕ} (hn : 1 ≤ n) :
    gelfandSeminormNumber T n = T.gelfandNumber (n - 1) := by
  classical
  rw [gelfandSeminormNumber_def]
  set S : Set ℝ≥0 := {ε : ℝ≥0 | 0 < ε ∧ ∃ (k : ℕ) (_ : k < n) (a : Fin k → StrongDual 𝕜 E),
    ∀ x : E, ‖T x‖₊ ≤ (⨆ i : Fin k, ‖a i x‖₊) + ε * ‖x‖₊}
  have hS_ne : S.Nonempty := ⟨‖T‖₊ + 1, add_pos_of_nonneg_of_pos bot_le zero_lt_one, 0, hn,
    Fin.elim0, fun x ↦ by rw [ciSup_of_empty, bot_eq_zero', zero_add]; exact
      (T.le_opNNNorm x).trans (mul_le_mul_of_nonneg_right le_self_add bot_le)⟩
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (le_csInf hS_ne ?_)
  · obtain ⟨M, hMcodim, hMnorm⟩ := T.exists_nnnorm_comp_subtypeL_lt_of_gelfandNumber_lt
      (lt_add_of_pos_right (T.gelfandNumber (n - 1)) hδ)
    let Mbar := M.topologicalClosure
    have : IsClosed (Mbar : Set E) := M.isClosed_topologicalClosure
    have hMbar_codim : Module.rank 𝕜 (E ⧸ Mbar) ≤ ↑(n - 1) := (LinearMap.rank_le_of_surjective _
      (Submodule.factor_surjective M.le_topologicalClosure)).trans hMcodim
    have : FiniteDimensional 𝕜 (E ⧸ Mbar) := finiteDim_of_rank_le hMbar_codim
    let k := Module.finrank 𝕜 (E ⧸ Mbar); let b := Module.finBasis 𝕜 (E ⧸ Mbar)
    have hk_le : k ≤ n - 1 := by exact_mod_cast (Module.finrank_eq_rank 𝕜 _).trans_le hMbar_codim
    let invCLM : (Fin k → 𝕜) →L[𝕜] (E ⧸ Mbar) := b.equivFun.symm.toLinearMap.toContinuousLinearMap
    have hMbar_norm : ‖T ∘L Mbar.subtypeL‖₊ ≤ ‖T ∘L M.subtypeL‖₊ := opNNNorm_le_bound _ _ fun x ↦ by
      exact_mod_cast ((isClosed_le (continuous_norm.comp T.continuous) (continuous_const.mul
        continuous_norm)).closure_subset_iff.mpr fun z hz ↦ by
          simpa using (T ∘L M.subtypeL).le_opNorm ⟨z, hz⟩) x.2
    let r : ℝ≥0 := ‖T ∘L Mbar.subtypeL‖₊; let C : ℝ≥0 := 2 * (r + ‖T‖₊) * ‖invCLM‖₊
    let a : Fin k → StrongDual 𝕜 E :=
      fun i ↦ ((C : ℝ) : 𝕜) • ((b.coord i).toContinuousLinearMap ∘L Mbar.mkQL)
    refine csInf_le (OrderBot.bddBelow S) ⟨add_pos_of_nonneg_of_pos bot_le hδ, k,
      lt_of_le_of_lt hk_le (Nat.sub_lt hn zero_lt_one), a, fun x ↦ ?_⟩
    obtain ⟨m, hm, hxm⟩ : ∃ m ∈ Mbar, ‖x - m‖ ≤ 2 * ‖Mbar.mkQ x‖ := by
      rcases eq_or_ne (Mbar.mkQ x) 0 with hx | hx
      · exact ⟨x, (Submodule.Quotient.mk_eq_zero Mbar).mp hx, by simp [hx]⟩
      obtain ⟨m, hm, hd⟩ := (Metric.infDist_lt_iff ⟨0, Mbar.zero_mem⟩).mp <| by
        rw [← Mbar.norm_mkQL_apply x]; exact lt_two_mul_self (norm_pos_iff.mpr hx)
      exact ⟨m, hm, dist_eq_norm x m ▸ hd.le⟩
    have hq_le : ‖Mbar.mkQ x‖₊ ≤ ‖invCLM‖₊ * ⨆ i : Fin k, ‖b.coord i (Mbar.mkQ x)‖₊ :=
      (show ‖Mbar.mkQ x‖ ≤ ‖invCLM‖ * ‖b.equivFun (Mbar.mkQ x)‖ by
        simpa [invCLM] using invCLM.le_opNorm (b.equivFun (Mbar.mkQ x))).trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr
          (show ‖b.equivFun (Mbar.mkQ x)‖₊ ≤ ⨆ i : Fin k, ‖b.coord i (Mbar.mkQ x)‖₊ by
            rw [Pi.nnNorm_def]; exact Finset.sup_le fun i _ ↦
              le_ciSup (Finite.bddAbove_range (fun j ↦ ‖b.coord j (Mbar.mkQ x)‖₊)) i))
          (norm_nonneg _))
    have ha_eq : (⨆ i : Fin k, ‖a i x‖₊) = C * ⨆ i : Fin k, ‖b.coord i (Mbar.mkQ x)‖₊ := by
      by_cases hk0 : k = 0; · have : IsEmpty (Fin k) := ⟨fun i ↦ by have := i.2; omega⟩; simp
      have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩
      simp_rw [show ∀ i : Fin k, ‖a i x‖₊ = C * ‖b.coord i (Mbar.mkQ x)‖₊ from fun i ↦ by
        dsimp [a]; rw [smul_apply, ContinuousLinearMap.comp_apply, Submodule.mkQL_apply,
          LinearMap.coe_toContinuousLinearMap', smul_eq_mul, nnNorm_mul]
        exact congrArg (· * _) (NNReal.coe_injective (by simp)), NNReal.mul_iSup]
    have hTx_nn : ‖T x‖₊ ≤ r * ‖x‖₊ + 2 * (r + ‖T‖₊) * ‖Mbar.mkQ x‖₊ := by
      have hm' : ‖m‖ ≤ ‖x‖ + ‖x - m‖ := by simpa using norm_sub_le x (x - m)
      have hTm : ‖T m‖ ≤ (r : ℝ) * ‖m‖ := by simpa [r] using (T ∘L Mbar.subtypeL).le_opNorm ⟨m, hm⟩
      have hTxm : ‖T x‖ ≤ ‖T m‖ + ‖T (x - m)‖ := by
        rw [show T x = T m + T (x - m) by rw [← map_add, add_sub_cancel]]; exact norm_add_le _ _
      exact_mod_cast (by
        nlinarith [T.le_opNorm (x - m), NNReal.coe_nonneg r, norm_nonneg T, hxm] :
          ‖T x‖ ≤ (r : ℝ) * ‖x‖ + 2 * (r + ‖T‖) * ‖Mbar.mkQ x‖)
    exact hTx_nn.trans ((add_le_add (mul_le_mul_of_nonneg_right (hMbar_norm.trans_lt hMnorm).le
      bot_le) (mul_le_mul_of_nonneg_left hq_le bot_le)).trans_eq (by rw [ha_eq]; dsimp [C]; ring))
  · rintro ε ⟨_, k, hk, a, ha⟩; let Φ := LinearMap.pi fun i : Fin k ↦ (a i : E →ₗ[𝕜] 𝕜)
    have hMcodim : Module.rank 𝕜 (E ⧸ LinearMap.ker Φ) ≤ ↑(n - 1) := by
      have h1 :=
        Φ.quotKerEquivRange.lift_rank_eq.le.trans (Cardinal.lift_le.mpr (Submodule.rank_le _))
      rw [rank_fin_fun, Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at h1
      exact h1.trans (Nat.cast_le.mpr (Nat.le_sub_one_of_lt hk))
    refine (T.gelfandNumber_le hMcodim).trans (opNNNorm_le_bound _ _ fun x ↦ ?_)
    have hax : ∀ i : Fin k, a i x.1 = 0 := fun i ↦ congrFun x.2 i
    have hx := ha x.1
    rw [show (⨆ i : Fin k, ‖a i x.1‖₊) = 0 by simp [hax], zero_add] at hx; exact hx

/-- An operator `T : E →L[𝕜] F` into a Banach space `F` is compact iff `cₙ(T) → 0`. -/
theorem isCompactOperator_iff_tendsto_gelfandNumber [CompleteSpace F] (T : E →L[𝕜] F) :
    IsCompactOperator T ↔ Tendsto (fun n ↦ (T.gelfandNumber n : ℝ)) atTop (nhds 0) := by
  let Tstar := (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E)
  rw [← ContinuousLinearMap.isCompactOperator_precomp_iff,
    ContinuousLinearMap.isCompactOperator_iff_forall_exists_finiteDimensional_quotient]
  simp_rw [← T.kolmogorovNumber_precomp, Metric.tendsto_atTop, Real.dist_eq, sub_zero]
  refine ⟨fun h ε hε ↦ ?_, fun ht ε hε ↦ ?_⟩
  · obtain ⟨G, _, hGnorm⟩ := h ε hε; refine ⟨Module.finrank 𝕜 G, fun n hn ↦ ?_⟩
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    have hGrank : Module.rank 𝕜 G ≤ n := by rw [← Module.finrank_eq_rank]; exact_mod_cast hn
    exact (by exact_mod_cast Tstar.kolmogorovNumber_le hGrank :
      (Tstar.kolmogorovNumber n : ℝ) ≤ ‖G.mkQL ∘L Tstar‖).trans_lt hGnorm
  · obtain ⟨N, hN⟩ := ht ε hε
    have h1 := hN N le_rfl; rw [abs_of_nonneg (NNReal.coe_nonneg _)] at h1
    obtain ⟨G, hGrank, hGnorm⟩ := Tstar.exists_nnnorm_mkQL_comp_lt_of_kolmogorovNumber_lt
      (by exact_mod_cast h1 : Tstar.kolmogorovNumber N < ⟨ε, hε.le⟩)
    exact ⟨G, finiteDim_of_rank_le hGrank, by exact_mod_cast hGnorm⟩

/-- Symmetrized approximation number identities. -/
theorem symmApproxNumber_identities [CompleteSpace E] (T : E →L[𝕜] F) (n : ℕ) :
    T.symmApproxNumber n =
      ((NormedSpace.toLpInftyUnitBall 𝕜 F).toContinuousLinearMap ∘L T).kolmogorovNumber n ∧
    T.symmApproxNumber n = ((NormedSpace.toLpInftyUnitBall 𝕜 F).toContinuousLinearMap ∘L T ∘L
      NormedSpace.fromLpOneUnitBall 𝕜 E).singularValue n ∧
    T.symmApproxNumber n = (T ∘L NormedSpace.fromLpOneUnitBall 𝕜 E).gelfandNumber n :=
  ⟨T.symmApproxNumber_def n, T.symmApproxNumber_eq_singularValue_comp n,
    T.symmApproxNumber_eq_gelfandNumber_comp n⟩
end Characterization

section LiftingExtensionRealizations
variable {𝕜 : Type u} [RCLike 𝕜]

/-- Re-export of the metric lifting property for `ℓ₁(I, 𝕜)`. -/
theorem hasMetricLiftingProperty_lp_one (I : Type v) :
    HasMetricLiftingProperty 𝕜 (lp (fun _ : I ↦ 𝕜) 1) :=
  NormedSpace.hasMetricLiftingProperty_lp_one 𝕜 I
/-- Re-export of the metric extension property for `ℓ_∞(I, 𝕜)`. -/
theorem hasMetricExtensionProperty_lp_infty (I : Type v) :
    HasMetricExtensionProperty 𝕜 (lp (fun _ : I ↦ 𝕜) ⊤) :=
  NormedSpace.hasMetricExtensionProperty_lp_infty 𝕜 I
/-- Equality `aₙ(T) = δₙ(T)` when the domain has the metric lifting property. -/
theorem singularValue_eq_kolmogorovNumber_of_lifting {E F : Type v} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (hE : HasMetricLiftingProperty 𝕜 E) (T : E →L[𝕜] F) (n : ℕ) :
    T.singularValue n = T.kolmogorovNumber n :=
  ContinuousLinearMap.singularValue_eq_kolmogorovNumber_of_hasMetricLiftingProperty hE T n
/-- Equality `aₙ(T) = cₙ(T)` when the codomain has the metric extension property. -/
theorem singularValue_eq_gelfandNumber_of_extension {E F : Type v} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (hF : HasMetricExtensionProperty 𝕜 F) (T : E →L[𝕜] F) (n : ℕ) :
    T.singularValue n = T.gelfandNumber n :=
  ContinuousLinearMap.singularValue_eq_gelfandNumber_of_hasMetricExtensionProperty hF T n

/-- Universal quotient realization: `X` is isometrically a quotient of `ℓ₁(B_X, 𝕜)`. -/
noncomputable def fromLpOneUnitBall_quotientEquiv (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] :
    (lp (fun _ : Metric.closedBall (0 : X) 1 ↦ 𝕜) 1 ⧸
      LinearMap.ker (NormedSpace.fromLpOneUnitBall 𝕜 X).toLinearMap) ≃ₗᵢ[𝕜] X := by
  let Q := NormedSpace.fromLpOneUnitBall 𝕜 X; let K := LinearMap.ker Q.toLinearMap
  have hlift (x : X) :
      ∃ ξ : lp (fun _ : Metric.closedBall (0 : X) 1 ↦ 𝕜) 1, Q ξ = x ∧ ‖ξ‖ ≤ ‖x‖ := by
    by_cases hx : x = 0; · subst hx; exact ⟨0, Q.map_zero, by simp⟩
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨ξ₀, hξ₀_ball, hξ₀_eq⟩ := NormedSpace.closedBall_subset_image_fromLpOneUnitBall 𝕜 X
      (by rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_algebraMap',
        Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx_pos.ne'] :
        ((‖x‖⁻¹ : ℝ) : 𝕜) • x ∈ Metric.closedBall (0 : X) 1)
    refine ⟨((‖x‖ : ℝ) : 𝕜) • ξ₀, by rw [map_smul, hξ₀_eq, smul_smul, ← RCLike.ofReal_mul,
      mul_inv_cancel₀ hx_pos.ne', RCLike.ofReal_one, one_smul], by
      rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_norm]
      exact mul_le_of_le_one_right (norm_nonneg x) (mem_closedBall_zero_iff.mp hξ₀_ball)⟩
  refine { LinearMap.quotKerEquivOfSurjective Q.toLinearMap
      (fun x ↦ let ⟨ξ, hξ, _⟩ := hlift x; ⟨ξ, hξ⟩) with norm_map' := fun q ↦ ?_ }
  obtain ⟨ξ, rfl⟩ := K.mkQ_surjective q; change ‖Q ξ‖ = ‖K.mkQ ξ‖
  refine le_antisymm (((K.liftQL Q le_rfl).le_opNorm (K.mkQ ξ)).trans (mul_le_of_le_one_left
    (norm_nonneg _) ((K.norm_liftQL_le Q le_rfl).trans (NormedSpace.norm_fromLpOneUnitBall_le
      𝕜 X)))) ?_
  obtain ⟨η, hQη, hη_le⟩ := hlift (Q ξ)
  have hmk : K.mkQ ξ = K.mkQ η :=
    (Submodule.Quotient.eq K).mpr (by change Q (ξ - η) = 0; rw [map_sub, hQη, sub_self])
  exact hmk ▸ (Submodule.Quotient.norm_mk_le K η).trans hη_le

/-- Universal isometric embedding of `Y` into `ℓ_∞(B_{Y^*}, 𝕜)`. -/
theorem isometry_toLpInftyUnitBall (Y : Type v) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    Isometry (NormedSpace.toLpInftyUnitBall 𝕜 Y) :=
  (NormedSpace.toLpInftyUnitBall 𝕜 Y).isometry
end LiftingExtensionRealizations

section CounterexampleL1C0
variable (𝕜 : Type u) [RCLike 𝕜]

/-- Canonical injection `lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] C₀(ℕ, 𝕜)`. -/
noncomputable def lpOneToCZero : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] C₀(ℕ, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨⟨fun n ↦ ξ n, continuous_of_discreteTopology⟩, by
        rw [cocompact_eq_atTop]; exact tendsto_zero_iff_norm_tendsto_zero.mpr
          (lp.hasSum_norm_one ξ).summable.tendsto_atTop_zero⟩
      map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
    1 fun ξ ↦ by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg ξ)).mpr
        (lp.norm_apply_le_norm one_ne_zero ξ)
/-- Coordinate evaluation of `lpOneToCZero`. -/
@[simp] theorem lpOneToCZero_apply (ξ : lp (fun _ : ℕ ↦ 𝕜) 1) (n : ℕ) :
    lpOneToCZero 𝕜 ξ n = ξ n := (rfl)
/-- Canonical injection `lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ⊤`. -/
noncomputable def lpOneToLpInfty : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ⊤ :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨fun n ↦ ξ n, (lp.memℓp ξ).of_exponent_ge le_top⟩
      map_add' := fun _ _ ↦ lp.ext rfl, map_smul' := fun _ _ ↦ lp.ext rfl }
    1 fun _ ↦ by rw [one_mul]; exact lp.norm_le_norm_of_exponent_le one_ne_zero le_top fun _ ↦ rfl
/-- Coordinate evaluation of `lpOneToLpInfty`. -/
@[simp] theorem lpOneToLpInfty_apply (ξ : lp (fun _ : ℕ ↦ 𝕜) 1) (n : ℕ) :
    lpOneToLpInfty 𝕜 ξ n = ξ n := (rfl)

/-- Every approximation number of `I : ℓ₁(ℕ) → c₀(ℕ)` equals `1`. -/
theorem singularValue_lpOneToCZero (n : ℕ) : (lpOneToCZero 𝕜).singularValue n = 1 := by
  let T := lpOneToCZero 𝕜; have hI_le : ‖T‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  refine le_antisymm ((T.singularValue_le_nnnorm n).trans (by exact_mod_cast hI_le))
    (ContinuousLinearMap.le_singularValue_iff.mpr fun A hA ↦ ?_)
  rw [← NNReal.coe_le_coe, NNReal.coe_one]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let W := LinearMap.range A.toLinearMap; have : FiniteDimensional 𝕜 W := finiteDim_of_rank_le hA
  let d := Module.finrank 𝕜 W; let b := Module.finBasis 𝕜 W
  let M : ℝ := ∑ i : Fin d, ‖(b.coord i).toContinuousLinearMap‖ * ‖A‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ by positivity
  let δ : ℝ := ε / (M + 1); have hδ : 0 < δ := div_pos hε (by positivity)
  have hex (i : Fin d) : ∃ K : ℕ, ∀ k ≥ K, ‖(b i : C₀(ℕ, 𝕜)) k‖ < δ := by
    simpa [Real.dist_eq] using Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp (by
      simpa [Nat.cofinite_eq_atTop] using (b i : C₀(ℕ, 𝕜)).tendsto_cofinite)) δ hδ
  choose K hK using hex; let k₀ := ∑ i : Fin d, K i
  let ek : lp (fun _ : ℕ ↦ 𝕜) 1 := lp.single 1 k₀ 1
  have hek_norm : ‖ek‖ = 1 := by simp [ek, lp.norm_single]
  let w : W := ⟨A ek, ⟨ek, rfl⟩⟩
  have hAek_k : ‖(A ek) k₀‖ ≤ M * δ := by
    have hw : (w : C₀(ℕ, 𝕜)) = ∑ i : Fin d, b.repr w i • (b i : C₀(ℕ, 𝕜)) := by
      simpa only [map_sum, map_smul, Submodule.coe_subtype] using
        congrArg W.subtype (b.sum_repr w).symm
    rw [show (A ek) k₀ = ∑ i : Fin d, b.repr w i * (b i : C₀(ℕ, 𝕜)) k₀ by
      simpa [w, smul_eq_mul] using congrArg (ZeroAtInftyContinuousMap.evalCLM 𝕜 k₀) hw]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.sum_mul _ _ δ).symm)
    rw [norm_mul]; exact mul_le_mul (((b.coord i).toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_left (by change ‖A ek‖ ≤ ‖A‖; simpa [hek_norm] using A.le_opNorm ek)
        (norm_nonneg _))) (hK i k₀ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i))).le (norm_nonneg _) (by positivity)
  have hMδ : M * δ < ε := by dsimp [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hsub : 1 - ‖(A ek) k₀‖ ≤ ‖((T - A) ek) k₀‖ := by
    change 1 - ‖(A ek) k₀‖ ≤ ‖(T ek) k₀ - (A ek) k₀‖
    rw [show (T ek) k₀ = 1 by simp [T, ek, lp.single_apply]]
    simpa using norm_sub_norm_le (1 : 𝕜) ((A ek) k₀)
  have hnorm : ‖((T - A) ek) k₀‖ ≤ ‖T - A‖ := ((BoundedContinuousFunction.norm_coe_le_norm _
    k₀).trans_eq ZeroAtInftyContinuousMap.norm_toBCF_eq_norm).trans
    (((T - A).le_opNorm ek).trans_eq (by rw [hek_norm, mul_one]))
  rw [coe_nnNorm]; linarith

/-- At `n = 0`, `a₀(I : ℓ₁ → ℓ_∞) = 1`. -/
theorem singularValue_lpOneToLpInfty_zero : (lpOneToLpInfty 𝕜).singularValue 0 = 1 := by
  rw [ContinuousLinearMap.singularValue_zero, ← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one]
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have h1 := (lpOneToLpInfty 𝕜).le_opNorm (lp.single 1 0 (1 : 𝕜))
  rw [show ‖lp.single (E := fun _ : ℕ ↦ 𝕜) 1 0 1‖ = 1 by simp [lp.norm_single], mul_one] at h1
  exact (by simp [lp.single_apply] : (1 : ℝ) = ‖lpOneToLpInfty 𝕜 (lp.single 1 0 1) 0‖).trans_le
    ((lp.norm_apply_le_norm ENNReal.top_ne_zero _ 0).trans h1)

/-- For `I^* : ℓ₁(ℕ) → ℓ_∞(ℕ)`, `aₙ(I^*) = 1/2` for all `1 ≤ n`. -/
theorem singularValue_lpOneToLpInfty {n : ℕ} (hn : 1 ≤ n) :
    (lpOneToLpInfty 𝕜).singularValue n = (1 / 2 : ℝ≥0) := by
  let T := lpOneToLpInfty 𝕜; refine le_antisymm ?_ ?_
  · refine (T.antitone_singularValue hn).trans ?_
    let half : lp (fun _ : ℕ ↦ 𝕜) ⊤ :=
      ⟨fun _ ↦ 1 / 2, memℓp_infty ⟨1 / 2, by rintro _ ⟨_, rfl⟩; simp⟩⟩
    have hsumm (ξ : lp (fun _ : ℕ ↦ 𝕜) 1) : Summable ξ :=
      Summable.of_norm (lp.hasSum_norm_one ξ).summable
    let A : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ⊤ := LinearMap.mkContinuous
      { toFun := fun ξ ↦ (∑' k : ℕ, ξ k) • half
        map_add' := fun ξ η ↦ by rw [show (fun k ↦ (ξ + η) k) = fun k ↦ ξ k + η k from rfl,
          (hsumm ξ).tsum_add (hsumm η), add_smul]
        map_smul' := fun c ξ ↦ by rw [show (fun k ↦ (c • ξ) k) = fun k ↦ c * ξ k from rfl,
          (hsumm ξ).tsum_mul_left c, RingHom.id_apply, smul_smul] }
      (1 / 2) fun ξ ↦ by
        change ‖(∑' k : ℕ, ξ k) • half‖ ≤ 1 / 2 * ‖ξ‖
        rw [norm_smul, mul_comm]
        exact mul_le_mul (lp.norm_le_of_forall_le (by norm_num) fun _ ↦ by simp [half])
          ((norm_tsum_le_tsum_norm (lp.hasSum_norm_one ξ).summable).trans_eq
            (lp.hasSum_norm_one ξ).tsum_eq) (norm_nonneg _) (by norm_num)
    refine (T.singularValue_le_nnnorm_sub ((Submodule.rank_mono
      (show LinearMap.range A.toLinearMap ≤ Submodule.span 𝕜 {half} from
        fun _ ⟨ξ, h⟩ ↦ h ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))).trans
      (by simpa using rank_span_le ({half} : Set _)))).trans ?_
    change ‖T - A‖₊ ≤ (1 / 2 : ℝ≥0); rw [← NNReal.coe_le_coe]
    refine opNorm_le_bound _ (by norm_num) fun ξ ↦
      lp.norm_le_of_forall_le (mul_nonneg (by norm_num) (norm_nonneg ξ)) fun m ↦ ?_
    let Cm : Set ℕ := ({m} : Finset ℕ)
    have hsplit_norm : ‖ξ‖ = ‖ξ m‖ + ∑' k : ↥Cmᶜ, ‖ξ k‖ := by
      rw [← (lp.hasSum_norm_one ξ).tsum_eq]; simpa [Cm] using
        ((lp.hasSum_norm_one ξ).summable.sum_add_tsum_compl (s := ({m} : Finset ℕ))).symm
    have hterm : ((T - A) ξ) m = (1 / 2 : 𝕜) * (ξ m - ∑' k : ↥Cmᶜ, ξ k) := by
      change ξ m - (∑' k : ℕ, ξ k) * (1 / 2 : 𝕜) = _
      rw [show (∑' k : ℕ, ξ k) = ξ m + ∑' k : ↥Cmᶜ, ξ k by
        simpa [Cm] using ((hsumm ξ).sum_add_tsum_compl (s := ({m} : Finset ℕ))).symm]; ring
    rw [hterm, norm_mul, show ‖(1 / 2 : 𝕜)‖ = 1 / 2 by norm_num, hsplit_norm]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl
      (norm_tsum_le_tsum_norm ((lp.hasSum_norm_one ξ).summable.subtype _)))) (by norm_num)
  · refine ContinuousLinearMap.le_singularValue_iff.mpr fun A hA ↦ ?_
    rw [← NNReal.coe_le_coe]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let e : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := fun k ↦ lp.single 1 k 1
    have he (k : ℕ) : ‖e k‖ ≤ 1 := by simp [e, lp.norm_single]
    obtain ⟨k, m, hkm, hdist⟩ := (LinearMap.HasFiniteRange.isCompactOperator
      (Module.Finite.iff_fg.mp (finiteDim_of_rank_le hA))).exists_dist_lt_of_norm_le
        (R := 1) he hε
    let d := e k - e m
    have h1 : (1 : ℝ) ≤ ‖(T - A) d‖ + ‖A d‖ := by
      have hk := (by simp [T, e, d, lp.single_apply, hkm.ne] : (1 : ℝ) = ‖T d k‖).trans_le
        (lp.norm_apply_le_norm ENNReal.top_ne_zero _ k)
      rw [← sub_add_cancel (T d) (A d)] at hk; exact hk.trans (norm_add_le _ _)
    have h3 : ‖(T - A) d‖ ≤ 2 * ‖T - A‖ := ((T - A).le_opNorm d).trans (by
      nlinarith [norm_sub_le (e k) (e m), he k, he m, norm_nonneg (T - A)])
    change ((1 / 2 : ℝ≥0) : ℝ) ≤ ‖T - A‖ + ε; push_cast
    linarith [show ‖A d‖ < ε by simpa [d, dist_eq_norm, map_sub] using hdist]

/-- Isometric duality `ℓ₁(ℕ, 𝕜) ≃ₗᵢ[𝕜] (c₀(ℕ, 𝕜))*`. -/
noncomputable def lpOneEquivDualCZero : lp (fun _ : ℕ ↦ 𝕜) 1 ≃ₗᵢ[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜) :=
  ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ
/-- Evaluation formula for `lpOneEquivDualCZero`. -/
@[simp] theorem lpOneEquivDualCZero_apply (a : lp (fun _ : ℕ ↦ 𝕜) 1) (x : C₀(ℕ, 𝕜)) :
    lpOneEquivDualCZero 𝕜 a x = ∑' n : ℕ, a n * x n :=
  ZeroAtInftyContinuousMap.dualEquiv_apply a x

private lemma singularValue_comp_iso_le {A B C D : Type u} [NormedAddCommGroup A]
    [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B] [NormedAddCommGroup C]
    [NormedSpace 𝕜 C] [NormedAddCommGroup D] [NormedSpace 𝕜 D] (L : B ≃ₗᵢ[𝕜] C)
    (M : A →L[𝕜] B) (R : D ≃ₗᵢ[𝕜] A) (n : ℕ) :
    (L.toLinearIsometry.toContinuousLinearMap ∘L M ∘L
      R.toLinearIsometry.toContinuousLinearMap).singularValue n ≤ M.singularValue n :=
  (ContinuousLinearMap.singularValue_comp_comp_le _ M _ n).trans ((mul_le_mul' (mul_le_mul'
    (by exact_mod_cast L.toLinearIsometry.norm_toContinuousLinearMap_le : ‖_‖₊ ≤ 1) le_rfl)
    (by exact_mod_cast R.toLinearIsometry.norm_toContinuousLinearMap_le : ‖_‖₊ ≤ 1)).trans_eq
    (by rw [one_mul, mul_one]))

/-- For the adjoint `(lpOneToCZero 𝕜)^* : c₀(ℕ)^* → ℓ₁(ℕ)^*`, `a₀(I^*) = 1` and
`aₙ(I^*) = 1/2` for `1 ≤ n`, witnessing `aₙ(I) ≠ aₙ(I^*)` for `1 ≤ n`. -/
theorem singularValue_precomp_lpOneToCZero (n : ℕ) :
    (precomp 𝕜 (lpOneToCZero 𝕜) :
      StrongDual 𝕜 C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)).singularValue n =
      if n = 0 then 1 else (1 / 2 : ℝ≥0) := by
  let e₁ := lpOneEquivDualCZero 𝕜; let e₂ := lp.dualEquiv 𝕜 ℕ ⊤ 1 ENNReal.one_ne_top
  let Tstar : StrongDual 𝕜 C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) :=
    precomp 𝕜 (lpOneToCZero 𝕜)
  have hfac : lpOneToLpInfty 𝕜 = e₂.symm.toLinearIsometry.toContinuousLinearMap ∘L Tstar ∘L
      e₁.toLinearIsometry.toContinuousLinearMap := by
    ext a k; change a k = e₂.symm (Tstar (e₁ a)) k; rw [lp.dualEquiv_symm_apply]
    change a k = lpOneEquivDualCZero 𝕜 a (lpOneToCZero 𝕜 (lp.single 1 k 1))
    rw [lpOneEquivDualCZero_apply, tsum_eq_single k fun m hm ↦ by simp [lp.single_apply, hm]]
    simp [lp.single_apply]
  have hinv : Tstar = e₂.toLinearIsometry.toContinuousLinearMap ∘L lpOneToLpInfty 𝕜 ∘L
      e₁.symm.toLinearIsometry.toContinuousLinearMap := by
    ext f x; rw [hfac]; change Tstar f x = e₂ (e₂.symm (Tstar (e₁ (e₁.symm f)))) x; simp
  rw [show Tstar.singularValue n = (lpOneToLpInfty 𝕜).singularValue n from le_antisymm
    (hinv ▸ singularValue_comp_iso_le 𝕜 e₂ (lpOneToLpInfty 𝕜) e₁.symm n)
    (hfac ▸ singularValue_comp_iso_le 𝕜 e₂.symm Tstar e₁ n)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [singularValue_lpOneToLpInfty_zero]; rfl
  · simp [Nat.ne_of_gt hn, singularValue_lpOneToLpInfty 𝕜 hn]
end CounterexampleL1C0

section Section2Theorems
variable {𝕜 : Type u} [RCLike 𝕜]

/-- **Principle of Local Reflexivity**: every normed space satisfies `HasLocalReflexivity`. -/
theorem hasLocalReflexivity_all (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    HasLocalReflexivity 𝕜 X := by
  rw [hasLocalReflexivity_iff]; intro E _ F _ ε hε
  let δ : ℝ := min 1 (ε / 4); have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨T, hT, hTG, hTJ⟩ := E.subtypeₗᵢ.exists_continuousLinearMap_of_doubleDual_norm_le_mul F hδ
  have hinj : Function.Injective T := fun e₁ e₂ heq ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (by
    have hle := (hT (e₁ - e₂)).2; rwa [map_sub, heq, sub_self, norm_zero, mul_zero] at hle))
  exact ⟨T, 1 + δ, 1 + δ, by linarith, by linarith,
    by nlinarith [min_le_left (1 : ℝ) (ε / 4), min_le_right (1 : ℝ) (ε / 4)], hinj,
    fun x hx ↦ hTJ ⟨_, hx⟩ x rfl, hTG, hT⟩

/-- **Runde's characterization of compact operators** by finite-dimensional quotients. -/
theorem runde_compact_iff_quotient {E : Type v} {F : Type w} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (T : E →L[𝕜] F) :
    IsCompactOperator T ↔
      ∀ ε : ℝ, 0 < ε → ∃ G : Submodule 𝕜 F, FiniteDimensional 𝕜 G ∧ ‖G.mkQL ∘L T‖ < ε :=
  ContinuousLinearMap.isCompactOperator_iff_forall_exists_finiteDimensional_quotient T
/-- **Hutton's theorem**: `aₙ(T^*) = aₙ(T)` for every compact operator. -/
theorem hutton_approxNumber_precomp {E : Type v} {F : Type w} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (hT : IsCompactOperator T) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).singularValue n = T.singularValue n :=
  ContinuousLinearMap.singularValue_precomp_eq_of_isCompactOperator T hT n
/-- Kolmogorov duality `δₙ(T^*) = δₙ(T)` under metric lifting and metric extension. -/
theorem kolmogorovNumber_precomp_eq {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (hE : HasMetricLiftingProperty 𝕜 E) (hF : HasMetricExtensionProperty 𝕜 F) (T : E →L[𝕜] F)
    (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).kolmogorovNumber n = T.kolmogorovNumber n :=
  ContinuousLinearMap.kolmogorovNumber_precomp_eq_of_lifting_of_extension hE hF T n
/-- Gelfand duality `cₙ(T^*) = cₙ(T)` for compact `T` under lifting and extension. -/
theorem gelfandNumber_precomp_eq {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (hE : HasMetricLiftingProperty 𝕜 E) (hF : HasMetricExtensionProperty 𝕜 F) (T : E →L[𝕜] F)
    (hT : IsCompactOperator T) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).gelfandNumber n = T.gelfandNumber n :=
  ContinuousLinearMap.gelfandNumber_precomp_eq_of_compact_of_lifting_of_extension hE hF T hT n

/-- Kolmogorov diameters converge to the Hausdorff ball measure of non-compactness. -/
theorem tendsto_kolmogorovNumber_eq_ballMeasureOp {E : Type v} {F : Type w} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    Tendsto (fun n ↦ (T.kolmogorovNumber n : ℝ)) atTop (nhds (ballMeasureOp T)) := by
  classical
  let D : Set F := T '' Metric.closedBall (0 : E) 1
  let S : Set ℝ := {r : ℝ | 0 < r ∧ ∃ (m : ℕ) (y : Fin m → F), D ⊆ ⋃ k, Metric.ball (y k) r}
  have hball_le (n : ℕ) : ballMeasureOp T ≤ (T.kolmogorovNumber n : ℝ) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨V, hVrank, hVnorm⟩ := T.exists_nnnorm_mkQL_comp_lt_of_kolmogorovNumber_lt
      (show T.kolmogorovNumber n < T.kolmogorovNumber n + ⟨ε / 2, (half_pos hε).le⟩ by
        exact_mod_cast lt_add_of_pos_right (T.kolmogorovNumber n : ℝ) (half_pos hε))
    have : FiniteDimensional 𝕜 V := finiteDim_of_rank_le hVrank
    have : ProperSpace V := FiniteDimensional.proper_rclike 𝕜 V; let r₀ : ℝ := ‖V.mkQL ∘L T‖
    obtain ⟨t, htfin, htcover⟩ := Metric.totallyBounded_iff.mp
      (isCompact_closedBall (0 : V) (‖T‖ + r₀ + ε / 4)).totallyBounded (ε / 4) (by positivity)
    have : Fintype t := htfin.fintype
    let m := Fintype.card t; let e := Fintype.equivFin t; let y : Fin m → F := fun k ↦ (e.symm k).1
    have hcov : D ⊆ ⋃ k : Fin m, Metric.ball (y k) (r₀ + ε / 2) := by
      rintro _ ⟨x, hx, rfl⟩; have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      have hinf : Metric.infDist (T x) (V : Set F) < r₀ + ε / 4 := by
        rw [← V.norm_mkQL_apply]; have := mul_le_mul_of_nonneg_left hx1 (norm_nonneg (V.mkQL ∘L T))
        exact ((V.mkQL ∘L T).le_opNorm x).trans_lt (by linarith)
      obtain ⟨v, hvV, hvdist⟩ := (Metric.infDist_lt_iff ⟨0, V.zero_mem⟩).mp hinf
      have hv_norm : ‖(⟨v, hvV⟩ : V)‖ ≤ ‖T‖ + r₀ + ε / 4 := by
        have h1 := norm_sub_le (T x) (T x - v); rw [sub_sub_cancel] at h1
        change ‖v‖ ≤ _; linarith [h1, (T.le_opNorm x).trans
          (mul_le_of_le_one_right (norm_nonneg T) hx1), dist_eq_norm (T x) v ▸ hvdist.le]
      obtain ⟨u, hut, huball⟩ := Set.mem_iUnion₂.mp (htcover (mem_closedBall_zero_iff.mpr hv_norm))
      refine Set.mem_iUnion.mpr ⟨e ⟨u, hut⟩, Metric.mem_ball.mpr ?_⟩
      have hvu : dist v u.1 < ε / 4 := by simpa [dist_eq_norm] using Metric.mem_ball.mp huball
      rw [show y (e ⟨u, hut⟩) = u.1 by simp [y]]; linarith [dist_triangle (T x) v u.1]
    rw [ballMeasureOp_def, ballMeasureSet_def]
    linarith [csInf_le (⟨0, fun _ hr ↦ hr.1.le⟩ : BddBelow S) ⟨by positivity, m, y, hcov⟩,
      show r₀ ≤ (T.kolmogorovNumber n : ℝ) + ε / 2 by exact_mod_cast hVnorm.le]
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (hball_le n), fun b hb ↦ ?_⟩
  rw [ballMeasureOp_def, ballMeasureSet_def] at hb
  have hne : S.Nonempty := ⟨‖T‖ + 1, by positivity, 1, fun _ ↦ 0, by
    rintro _ ⟨x, hx, rfl⟩; refine Set.mem_iUnion.mpr ⟨0, Metric.mem_ball.mpr ?_⟩
    have := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg T)
    linarith [dist_zero_right (T x), T.le_opNorm x]⟩
  obtain ⟨r, ⟨hr, m, y, hcov⟩, hrb⟩ :=
    (csInf_lt_iff (⟨0, fun _ h ↦ h.1.le⟩ : BddBelow S) hne).mp hb
  let G := Submodule.span 𝕜 (Set.range y)
  have hGrank : Module.rank 𝕜 G ≤ m :=
    (rank_span_le (Set.range y)).trans (by simpa using Cardinal.mk_range_le_lift (f := y))
  have hGbound : ‖G.mkQL ∘L T‖ ≤ r := opNorm_le_bound _ hr.le fun x ↦ by
    by_cases hx0 : ‖x‖ = 0; · exact ((G.mkQL ∘L T).le_opNorm x).trans_eq (by simp [hx0])
    have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    let x₀ : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov ⟨x₀, by rw [Metric.mem_closedBall, dist_zero_right,
      norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hxpos.ne'], rfl⟩)
    have hmk_le : ‖G.mkQL (T x₀)‖ ≤ r := G.norm_mkQL_apply (T x₀) ▸ (Metric.infDist_le_dist_of_mem
      (Submodule.subset_span (Set.mem_range_self k))).trans (Metric.mem_ball.mp hk).le
    rw [show G.mkQL (T x₀) = ((‖x‖⁻¹ : ℝ) : 𝕜) • (G.mkQL ∘L T) x from
      map_smul (G.mkQL ∘L T) ((‖x‖⁻¹ : ℝ) : 𝕜) x, norm_smul, norm_algebraMap',
      Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_le_iff₀ hxpos] at hmk_le
    exact hmk_le.trans_eq (mul_comm _ _)
  exact eventually_atTop.mpr ⟨m, fun n hn ↦ ((show (T.kolmogorovNumber n : ℝ) ≤ ‖G.mkQL ∘L T‖
    by exact_mod_cast T.kolmogorovNumber_le (hGrank.trans (Nat.cast_le.mpr hn))).trans
    hGbound).trans_lt hrb⟩

/-- **Astala's theorem**: under lifting and extension, `χ(T^*) = χ(T)`. -/
theorem ballMeasureOp_precomp_eq_of_lifting_of_extension {E F : Type v} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (hE : HasMetricLiftingProperty 𝕜 E) (hF : HasMetricExtensionProperty 𝕜 F) (T : E →L[𝕜] F) :
    ballMeasureOp (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) = ballMeasureOp T := by
  have h2 := tendsto_kolmogorovNumber_eq_ballMeasureOp
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E)
  simp_rw [kolmogorovNumber_precomp_eq hE hF T] at h2
  exact tendsto_nhds_unique h2 (tendsto_kolmogorovNumber_eq_ballMeasureOp T)
end Section2Theorems

section HasumiSeever
open ZeroAtInftyContinuousMap (dualEquiv)

variable {𝕜 : Type u} [RCLike 𝕜]

private lemma mem_of_clusterPt_isClosed {α : Type*} [TopologicalSpace α] {F : Filter α}
    {f : α} (hf : ClusterPt f F) {s : Set α} (hs : IsClosed s) (hF : ∀ᶠ x in F, x ∈ s) :
    f ∈ s := by_contra fun hnot ↦ hf.neBot.ne <| Filter.empty_mem_iff_bot.mp <| by
  simpa only [Set.ofPred_mem_eq, Set.inter_compl_self] using Filter.inter_mem
    (Filter.mem_inf_of_right hF) (Filter.mem_inf_of_left (hs.isOpen_compl.mem_nhds hnot))

/-- **Hasumi--Seever theorem (part 1)**: if `X` has metric lifting, `X^*` has metric extension.
-/
theorem hasMetricExtensionProperty_strongDual_of_hasMetricLiftingProperty
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX : HasMetricLiftingProperty 𝕜 X) : HasMetricExtensionProperty 𝕜 (StrongDual 𝕜 X) := by
  rw [hasMetricExtensionProperty_iff]; intro Z _ _ _ M _ T
  by_cases hT0 : T = 0; · subst hT0; exact ⟨0, by simp, by simp⟩
  let F := M.orthogonalBilin (topDualPairing 𝕜 Z).flip
  have hF_closed : IsClosed (F : Set (StrongDual 𝕜 Z)) := by
    dsimp [F]; rw [← Submodule.ker_precomp_subtypeL M]
    exact isClosed_singleton.preimage (precomp 𝕜 M.subtypeL).continuous
  let iso := M.quotientAnnihilatorEquivDual
  let JX := (inclusionInDoubleDualLi 𝕜 (E := X)).toContinuousLinearMap
  let T₀ := iso.symm.toLinearIsometry.toContinuousLinearMap ∘L
    ((precomp 𝕜 T : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 M) ∘L JX)
  have hT₀_norm : ‖T₀‖ ≤ ‖T‖ := opNorm_le_bound _ (norm_nonneg T) fun x ↦ by
    change ‖iso.symm ((precomp 𝕜 T) (JX x))‖ ≤ ‖T‖ * ‖x‖
    rw [iso.symm.norm_map]; refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
    dsimp [JX]; rw [norm_precomp T, (inclusionInDoubleDualLi 𝕜 (E := X)).norm_map]
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1); have hε_pos (k : ℕ) : 0 < ε k := by positivity
  choose L hLlift hLnorm using fun k : ℕ ↦
    (hasMetricLiftingProperty_iff _ _).mp hX (StrongDual 𝕜 Z) F T₀ (hε_pos k)
  let JZ := (inclusionInDoubleDualLi 𝕜 (E := Z)).toContinuousLinearMap
  let Sseq : ℕ → Z →L[𝕜] StrongDual 𝕜 X := fun k ↦
    (precomp 𝕜 (L k) : StrongDual 𝕜 (StrongDual 𝕜 Z) →L[𝕜] StrongDual 𝕜 X).comp JZ
  have hSseq_norm (k : ℕ) : ‖Sseq k‖ ≤ (1 + ε k) * ‖T‖ :=
    ((opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (inclusionInDoubleDualLi 𝕜 (E := Z)).norm_toContinuousLinearMap_le).trans_eq
      (norm_precomp _))).trans ((hLnorm k).trans (by gcongr))
  have hSseq_ext (k : ℕ) (m : M) (x : X) : Sseq k m.1 x = (T m) x := DFunLike.congr_fun (by
    rw [← M.quotientAnnihilatorEquivDual_mk (L k x)]
    change iso ((F.mkQL ∘L L k) x) = (precomp 𝕜 T) (JX x)
    rw [DFunLike.congr_fun (hLlift k) x]; simp [T₀, iso] :
    (L k x).comp M.subtypeL = (precomp 𝕜 T) (JX x)) m
  let p : ℕ → Z → WeakDual 𝕜 X := fun k z ↦ StrongDual.toWeakDual (Sseq k z)
  obtain ⟨f, _, hf_clust⟩ := (isCompact_univ_pi fun z ↦
    WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) (2 * ‖T‖ * ‖z‖)).exists_clusterPt
    (f := Filter.map p atTop) (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr
      (Eventually.of_forall fun k z _ ↦ by
        rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
        change ‖Sseq k z‖ ≤ 2 * ‖T‖ * ‖z‖
        have hε1 : ε k ≤ 1 := by dsimp [ε]; rw [div_le_one (by positivity)]; linarith
        exact ((Sseq k).le_opNorm z).trans ((mul_le_mul_of_nonneg_right (hSseq_norm k)
          (norm_nonneg z)).trans (by gcongr; linarith)))))
  have heval (z : Z) (x : X) : Continuous fun g : Z → WeakDual 𝕜 X ↦ (g z) x :=
    (WeakBilin.eval_continuous (topDualPairing 𝕜 X) x).comp (continuous_apply z)
  have hzero (φ : (Z → WeakDual 𝕜 X) → 𝕜) (hφ : Continuous φ) (hk : ∀ k, φ (p k) = 0) :
      φ f = 0 := mem_of_clusterPt_isClosed hf_clust (isClosed_singleton.preimage hφ)
    (Filter.eventually_map.mpr (Eventually.of_forall hk))
  have hnorm_bound (z : Z) (x : X) : ‖(f z) x‖ ≤ ‖T‖ * ‖z‖ * ‖x‖ := by
    have hlim : Tendsto (fun k₀ : ℕ ↦ (1 + ε k₀) * ‖T‖ * ‖z‖ * ‖x‖) atTop
        (nhds ((1 + 0) * ‖T‖ * ‖z‖ * ‖x‖)) := (((tendsto_const_nhds.add
          tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _).mul_const _).mul_const _
    simpa only [add_zero, one_mul] using ge_of_tendsto hlim (Eventually.of_forall fun k₀ ↦
      mem_of_clusterPt_isClosed hf_clust (isClosed_Iic.preimage (heval z x).norm)
        (Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨k₀, fun k hk ↦ by
          change ‖Sseq k z x‖ ≤ (1 + ε k₀) * ‖T‖ * ‖z‖ * ‖x‖
          have hε_le : ε k ≤ ε k₀ := one_div_le_one_div_of_le (by positivity) (by gcongr)
          have hk₀ : ‖Sseq k‖ ≤ (1 + ε k₀) * ‖T‖ := (hSseq_norm k).trans (by gcongr)
          exact ((Sseq k z).le_opNorm x).trans <| (mul_le_mul_of_nonneg_right
            ((Sseq k).le_opNorm z) (norm_nonneg x)).trans (by gcongr)⟩)))
  let S : Z →L[𝕜] StrongDual 𝕜 X := LinearMap.mkContinuous
    { toFun := fun z ↦ WeakDual.toStrongDual (f z)
      map_add' := fun z₁ z₂ ↦ ContinuousLinearMap.ext fun x ↦ by
        rw [← sub_eq_zero]
        change (f (z₁ + z₂)) x - ((f z₁) x + (f z₂) x) = 0; rw [sub_add_eq_sub_sub]
        exact hzero _ (((heval (z₁ + z₂) x).sub (heval z₁ x)).sub (heval z₂ x)) fun k ↦ by
          change Sseq k (z₁ + z₂) x - Sseq k z₁ x - Sseq k z₂ x = 0; rw [map_add, add_apply]; ring
      map_smul' := fun c z ↦ ContinuousLinearMap.ext fun x ↦ sub_eq_zero.mp (hzero _
        ((heval (c • z) x).sub (continuous_const.mul (heval z x))) fun k ↦ by
        change Sseq k (c • z) x - c * Sseq k z x = 0; rw [map_smul, smul_apply]; ring) }
    ‖T‖ fun z ↦ opNorm_le_bound _ (by positivity) (hnorm_bound z)
  have hS_ext : S ∘L M.subtypeL = T := ContinuousLinearMap.ext fun m ↦ ContinuousLinearMap.ext
    fun x ↦ sub_eq_zero.mp (hzero _ ((heval m.1 x).sub continuous_const) fun k ↦
      sub_eq_zero.mpr (hSseq_ext k m x))
  refine ⟨S, hS_ext, le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _)
    ((hS_ext ▸ opNorm_comp_le S M.subtypeL).trans
      ((mul_le_mul_of_nonneg_left M.norm_subtypeL_le (norm_nonneg S)).trans_eq (mul_one _)))⟩

/-- Collapse `δₙ(T^*) = aₙ(T^*) = cₙ(T^*)` when `E` and `F^*` have metric lifting. -/
theorem snumber_precomp_collapse_of_lifting_of_lifting
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (hE : HasMetricLiftingProperty 𝕜 E) (hFstar : HasMetricLiftingProperty 𝕜 (StrongDual 𝕜 F))
    (T : E →L[𝕜] F) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).kolmogorovNumber n =
      (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).singularValue n ∧
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).singularValue n =
      (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).gelfandNumber n :=
  let Tstar : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E := precomp 𝕜 T
  ⟨(ContinuousLinearMap.singularValue_eq_kolmogorovNumber_of_hasMetricLiftingProperty
      hFstar Tstar n).symm,
    ContinuousLinearMap.singularValue_eq_gelfandNumber_of_hasMetricExtensionProperty
      (hasMetricExtensionProperty_strongDual_of_hasMetricLiftingProperty hE) Tstar n⟩

private lemma finite_of_compact_t2_finiteDimensional_continuousMap (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [FiniteDimensional 𝕜 C(K, 𝕜)] : Finite K := by
  by_contra hnot
  rw [not_finite_iff_infinite] at hnot
  have : NormalSpace K := inferInstance
  let m : ℕ := Module.finrank 𝕜 C(K, 𝕜) + 1
  let p : Fin m → K := fun i ↦ Infinite.natEmbedding K i
  have hp_inj : Function.Injective p := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  have hex : ∀ i : Fin m, ∃ g : C(K, ℝ),
      g (p i) = 1 ∧ ∀ j : Fin m, j ≠ i → g (p j) = 0 := fun i ↦ by
    let s : Set K := p '' {j : Fin m | j ≠ i}
    have hs_closed : IsClosed s := (Set.toFinite _).image p |>.isClosed
    have ht_closed : IsClosed ({p i} : Set K) := isClosed_singleton
    have hdisj : Disjoint s {p i} := Set.disjoint_singleton_right.mpr <| by
      rintro ⟨j, hji, hj_eq⟩
      exact hji (hp_inj hj_eq)
    obtain ⟨g, hgs, hgt, _⟩ := exists_continuous_zero_one_of_isClosed hs_closed ht_closed hdisj
    refine ⟨g, hgt (Set.mem_singleton _), fun j hji ↦ hgs ⟨j, hji, rfl⟩⟩
  choose g hg1 hg0 using hex
  let f : Fin m → C(K, 𝕜) := fun i ↦
    ⟨fun k ↦ (g i k : 𝕜), RCLike.continuous_ofReal.comp (g i).continuous⟩
  have hli : LinearIndependent 𝕜 f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have heval := congrArg (fun φ : C(K, 𝕜) ↦ φ (p j)) hc
    have hsum : (∑ i : Fin m, c i • f i) (p j) = ∑ i : Fin m, c i * ((g i (p j) : ℝ) : 𝕜) := by
      simp [f, ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]
    rw [hsum, Finset.sum_eq_single j] at heval
    · simpa [hg1 j] using heval
    · intro i _ hij
      simp [hg0 i j hij.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

private noncomputable def continuousMapEquivZeroAtInfty (K : Type*) [TopologicalSpace K]
    [CompactSpace K] : C(K, 𝕜) ≃ₗᵢ[𝕜] C₀(K, 𝕜) where
  toFun := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
  invFun := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty.symm
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := le_antisymm
    ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun x ↦
      ContinuousMap.norm_coe_le_norm f x)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦
      ZeroAtInftyContinuousMap.norm_coe_le_norm
        (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f) x)

private noncomputable def strongDualCongrOfEquiv {A : Type*} {B : Type*}
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (e : A ≃ₗᵢ[𝕜] B) : StrongDual 𝕜 B ≃ₗᵢ[𝕜] StrongDual 𝕜 A where
  toFun g := g.comp e.toLinearIsometry.toContinuousLinearMap
  invFun f := f.comp e.symm.toLinearIsometry.toContinuousLinearMap
  left_inv g := ContinuousLinearMap.ext fun b ↦ by simp
  right_inv f := ContinuousLinearMap.ext fun a ↦ by simp
  map_add' g₁ g₂ := ContinuousLinearMap.ext fun a ↦ by simp
  map_smul' c g := ContinuousLinearMap.ext fun a ↦ by simp
  norm_map' g := le_antisymm
    ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg g)
      e.toLinearIsometry.norm_toContinuousLinearMap_le))
    (by
      have heq : g = (g.comp e.toLinearIsometry.toContinuousLinearMap).comp
          e.symm.toLinearIsometry.toContinuousLinearMap :=
        ContinuousLinearMap.ext fun b ↦ by simp
      conv_lhs => rw [heq]
      exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        e.symm.toLinearIsometry.norm_toContinuousLinearMap_le))

private noncomputable def lpOneEquivCongr {α : Type*} {β : Type*} (σ : α ≃ β) :
    lp (fun _ : α ↦ 𝕜) 1 ≃ₗᵢ[𝕜] lp (fun _ : β ↦ 𝕜) 1 where
  toFun x := ⟨x ∘ σ.symm, memℓp_gen <| by
    have hs := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)
    simp only [ENNReal.toReal_one, Real.rpow_one] at hs ⊢
    exact (σ.symm.summable_iff (f := fun a ↦ ‖x a‖)).mpr hs⟩
  invFun y := ⟨y ∘ σ, memℓp_gen <| by
    have hs := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)
    simp only [ENNReal.toReal_one, Real.rpow_one] at hs ⊢
    exact (σ.summable_iff (f := fun b ↦ ‖y b‖)).mpr hs⟩
  left_inv x := lp.ext (funext fun a ↦ by simp)
  right_inv y := lp.ext (funext fun b ↦ by simp)
  map_add' _ _ := lp.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := lp.ext (funext fun _ ↦ rfl)
  norm_map' x := by
    have hp1 : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp1, lp.norm_eq_tsum_rpow hp1]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    exact σ.symm.tsum_eq (fun a ↦ ‖x a‖)

private lemma hasMetricLiftingProperty_of_linearIsometryEquiv {X Z : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (e : X ≃ₗᵢ[𝕜] Z) (hX : HasMetricLiftingProperty 𝕜 X) :
    HasMetricLiftingProperty 𝕜 Z := by
  rw [hasMetricLiftingProperty_iff] at hX ⊢
  intro Y _ _ _ F _ T ε hε
  obtain ⟨S₀, hS₀lift, hS₀norm⟩ :=
    hX Y F (T ∘L e.toLinearIsometry.toContinuousLinearMap) hε
  let S : Z →L[𝕜] Y := S₀ ∘L e.symm.toLinearIsometry.toContinuousLinearMap
  have hSlift : F.mkQL ∘L S = T := by
    ext z
    calc (F.mkQL ∘L S) z = (F.mkQL ∘L S₀) (e.symm z) := rfl
      _ = (T ∘L e.toLinearIsometry.toContinuousLinearMap) (e.symm z) := by rw [hS₀lift]
      _ = T (e (e.symm z)) := rfl
      _ = T z := by simp
  have hT₀ : ‖T ∘L e.toLinearIsometry.toContinuousLinearMap‖ ≤ ‖T‖ :=
    (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg T)
      e.toLinearIsometry.norm_toContinuousLinearMap_le)
  have hS : ‖S‖ ≤ ‖S₀‖ := (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg S₀)
    e.symm.toLinearIsometry.norm_toContinuousLinearMap_le)
  exact ⟨S, hSlift, hS.trans (hS₀norm.trans (mul_le_mul_of_nonneg_left hT₀ (by linarith)))⟩

private lemma exists_lpOne_equiv_strongDual_of_finiteDimensional_mep
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
    (hY : HasMetricExtensionProperty 𝕜 Y) :
    ∃ d : ℕ, Nonempty (lp (fun _ : Fin d ↦ 𝕜) 1 ≃ₗᵢ[𝕜] StrongDual 𝕜 Y) := by
  have : CompleteSpace Y := FiniteDimensional.completeSpace 𝕜 Y
  obtain ⟨K, _, _, _, _, ⟨e⟩⟩ :=
    NormedSpace.exists_extremallyDisconnected_linearIsometryEquiv_of_isLambdaInjective_one
      ((NormedSpace.isLambdaInjective_one_iff_hasMetricExtensionProperty 𝕜 Y).mpr hY)
  have : FiniteDimensional 𝕜 C(K, 𝕜) := e.toLinearEquiv.finiteDimensional
  have : Finite K := finite_of_compact_t2_finiteDimensional_continuousMap (𝕜 := 𝕜) K
  have : Fintype K := Fintype.ofFinite K
  let eC₀ : Y ≃ₗᵢ[𝕜] C₀(K, 𝕜) := e.trans (continuousMapEquivZeroAtInfty (𝕜 := 𝕜) K)
  let σ : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  exact ⟨Fintype.card K,
    ⟨((lpOneEquivCongr (𝕜 := 𝕜) σ).trans (dualEquiv 𝕜 K)).trans
      (strongDualCongrOfEquiv (𝕜 := 𝕜) eC₀)⟩⟩

private def binarySign (n j : ℕ) : ℝ := if (j / 2 ^ n) % 2 = 0 then 1 else -1

private lemma binarySign_sq (n j : ℕ) :
    ((binarySign n j : ℝ) : 𝕜) * ((binarySign n j : ℝ) : 𝕜) = 1 := by
  dsimp [binarySign]
  split_ifs <;> simp

private lemma binarySign_add_pow_two_of_lt {n N j : ℕ} (hn : n < N) :
    binarySign n (2 ^ N + j) = binarySign n j := by
  dsimp [binarySign]
  have hdiv : 2 ^ N = 2 ^ n * (2 * 2 ^ (N - n - 1)) := by
    rw [← mul_assoc, ← pow_succ, ← pow_add]
    congr 1
    omega
  rw [hdiv, add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

private lemma binarySign_self_of_lt {N j : ℕ} (hj : j < 2 ^ N) :
    binarySign N j = 1 ∧ binarySign N (2 ^ N + j) = -1 := by
  dsimp [binarySign]
  have h0 : j / 2 ^ N = 0 := Nat.div_eq_of_lt hj
  have h1 : (2 ^ N + j) / 2 ^ N = 1 := by
    rw [add_comm, Nat.add_div_right _ (by positivity), h0]
  simp [h0, h1]

private lemma sum_range_pow_two_norm_sq_binarySign (N : ℕ) (c : ℕ → 𝕜) :
    ∑ j ∈ Finset.range (2 ^ N),
        ‖∑ n ∈ Finset.range N, ((binarySign n j : ℝ) : 𝕜) * c n‖ ^ 2 =
      (2 ^ N : ℝ) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', two_mul, Finset.sum_range_add]
    have hpara : ∀ a b : 𝕜, ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b ↦ by
      rw [← RCLike.normSq_eq_def', ← RCLike.normSq_eq_def', ← RCLike.normSq_eq_def',
        ← RCLike.normSq_eq_def', RCLike.normSq_add, RCLike.normSq_sub]
      ring
    have hpair : ∀ j ∈ Finset.range (2 ^ N),
        ‖∑ n ∈ Finset.range (N + 1), ((binarySign n j : ℝ) : 𝕜) * c n‖ ^ 2 +
          ‖∑ n ∈ Finset.range (N + 1), ((binarySign n (2 ^ N + j) : ℝ) : 𝕜) * c n‖ ^ 2 =
        2 * ‖∑ n ∈ Finset.range N, ((binarySign n j : ℝ) : 𝕜) * c n‖ ^ 2 + 2 * ‖c N‖ ^ 2 := by
      intro j hj
      obtain ⟨hs0, hs1⟩ := binarySign_self_of_lt (Finset.mem_range.mp hj)
      have hL : (∑ n ∈ Finset.range (N + 1), ((binarySign n j : ℝ) : 𝕜) * c n) =
          (∑ n ∈ Finset.range N, ((binarySign n j : ℝ) : 𝕜) * c n) + c N := by
        rw [Finset.sum_range_succ, hs0, RCLike.ofReal_one, one_mul]
      have hR : (∑ n ∈ Finset.range (N + 1), ((binarySign n (2 ^ N + j) : ℝ) : 𝕜) * c n) =
          (∑ n ∈ Finset.range N, ((binarySign n j : ℝ) : 𝕜) * c n) - c N := by
        rw [Finset.sum_range_succ, hs1, RCLike.ofReal_neg, RCLike.ofReal_one, neg_mul, one_mul,
          ← sub_eq_add_neg]
        congr 1
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [binarySign_add_pow_two_of_lt (Finset.mem_range.mp hn)]
      rw [hL, hR]
      exact hpara _ _
    calc (∑ j ∈ Finset.range (2 ^ N),
            ‖∑ n ∈ Finset.range (N + 1), ((binarySign n j : ℝ) : 𝕜) * c n‖ ^ 2) +
          (∑ j ∈ Finset.range (2 ^ N),
            ‖∑ n ∈ Finset.range (N + 1), ((binarySign n (2 ^ N + j) : ℝ) : 𝕜) * c n‖ ^ 2)
        = ∑ j ∈ Finset.range (2 ^ N),
            (‖∑ n ∈ Finset.range (N + 1), ((binarySign n j : ℝ) : 𝕜) * c n‖ ^ 2 +
              ‖∑ n ∈ Finset.range (N + 1), ((binarySign n (2 ^ N + j) : ℝ) : 𝕜) * c n‖ ^ 2) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ j ∈ Finset.range (2 ^ N),
            (2 * ‖∑ n ∈ Finset.range N, ((binarySign n j : ℝ) : 𝕜) * c n‖ ^ 2 +
              2 * ‖c N‖ ^ 2) := Finset.sum_congr rfl hpair
      _ = 2 * (∑ j ∈ Finset.range (2 ^ N),
            ‖∑ n ∈ Finset.range N, ((binarySign n j : ℝ) : 𝕜) * c n‖ ^ 2) +
            (2 ^ N : ℝ) * (2 * ‖c N‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = 2 * ((2 ^ N : ℝ) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2) +
            (2 ^ N : ℝ) * (2 * ‖c N‖ ^ 2) := by rw [ih]
      _ = (2 ^ (N + 1) : ℝ) * (∑ n ∈ Finset.range N, ‖c n‖ ^ 2 + ‖c N‖ ^ 2) := by
          rw [pow_succ']; ring
      _ = (2 ^ (N + 1) : ℝ) * ∑ n ∈ Finset.range (N + 1), ‖c n‖ ^ 2 := by
          rw [Finset.sum_range_succ]

private lemma sum_range_pow_two_norm_binarySign_le (N : ℕ) (c : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ∑ j ∈ Finset.range (2 ^ N),
        ‖∑ n ∈ Finset.range N, ((binarySign n j : ℝ) : 𝕜) * c n‖ ≤
      (2 ^ N : ℝ) * ‖c‖ := by
  have hsq_sum : (∑ n ∈ Finset.range N, ‖c n‖ ^ 2) ≤ ‖c‖ ^ 2 := by
    have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hts : (∑' n : ℕ, ‖c n‖ ^ (2 : ℝ)) = ‖c‖ ^ 2 := by
      have h := (lp.norm_rpow_eq_tsum hp2 c).symm
      simpa [ENNReal.toReal_ofNat] using h
    rw [← hts]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      ((lp.memℓp c).summable hp2).sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (2 ^ N))
    (f := fun j ↦ ‖∑ n ∈ Finset.range N, ((binarySign n j : ℝ) : 𝕜) * c n‖)
  rw [Finset.card_range, Nat.cast_pow, Nat.cast_ofNat,
    sum_range_pow_two_norm_sq_binarySign] at hcs
  have hsq_le :
      (∑ j ∈ Finset.range (2 ^ N),
          ‖∑ n ∈ Finset.range N, ((binarySign n j : ℝ) : 𝕜) * c n‖) ^ 2 ≤
        ((2 ^ N : ℝ) * ‖c‖) ^ 2 := by
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2) N, sq_nonneg ((2 : ℝ) ^ N)]
  exact le_of_sq_le_sq hsq_le (by positivity)

private noncomputable def binaryAve (N : ℕ) (c : lp (fun _ : ℕ ↦ 𝕜) 2)
    (x : lp (fun _ : ℕ ↦ 𝕜) ⊤) : 𝕜 :=
  ((2 : ℝ) ^ N)⁻¹ •
    ∑ j ∈ Finset.range (2 ^ N), x j * ∑ n ∈ Finset.range N, ((binarySign n j : ℝ) : 𝕜) * c n

private lemma norm_binaryAve_le (N : ℕ) (c : lp (fun _ : ℕ ↦ 𝕜) 2)
    (x : lp (fun _ : ℕ ↦ 𝕜) ⊤) : ‖binaryAve N c x‖ ≤ ‖c‖ * ‖x‖ := by
  dsimp [binaryAve]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ j ∈ Finset.range (2 ^ N),
      x j * ∑ n ∈ Finset.range N, ((binarySign n j : ℝ) : 𝕜) * c n‖ ≤
      ‖x‖ * ((2 ^ N : ℝ) * ‖c‖) := by
    calc ‖∑ j ∈ Finset.range (2 ^ N),
            x j * ∑ n ∈ Finset.range N, ((binarySign n j : ℝ) : 𝕜) * c n‖
        ≤ ∑ j ∈ Finset.range (2 ^ N),
            ‖x j * ∑ n ∈ Finset.range N, ((binarySign n j : ℝ) : 𝕜) * c n‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (2 ^ N),
            ‖x‖ * ‖∑ n ∈ Finset.range N, ((binarySign n j : ℝ) : 𝕜) * c n‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (lp.norm_apply_le_norm ENNReal.top_ne_zero x j) (norm_nonneg _)
      _ = ‖x‖ * ∑ j ∈ Finset.range (2 ^ N),
            ‖∑ n ∈ Finset.range N, ((binarySign n j : ℝ) : 𝕜) * c n‖ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ‖x‖ * ((2 ^ N : ℝ) * ‖c‖) :=
          mul_le_mul_of_nonneg_left (sum_range_pow_two_norm_binarySign_le N c) (norm_nonneg x)
  calc ((2 : ℝ) ^ N)⁻¹ * ‖∑ j ∈ Finset.range (2 ^ N),
          x j * ∑ n ∈ Finset.range N, ((binarySign n j : ℝ) : 𝕜) * c n‖
      ≤ ((2 : ℝ) ^ N)⁻¹ * (‖x‖ * ((2 ^ N : ℝ) * ‖c‖)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ‖c‖ * ‖x‖ := by field_simp

private noncomputable def binaryVec (k : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) ⊤ :=
  ⟨fun j ↦ ((binarySign k j : ℝ) : 𝕜), memℓp_infty ⟨1, by
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [RCLike.norm_ofReal]
    dsimp [binarySign]
    split_ifs <;> norm_num⟩⟩

private lemma norm_binaryVec_le (k : ℕ) : ‖binaryVec (𝕜 := 𝕜) k‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
  change ‖((binarySign k j : ℝ) : 𝕜)‖ ≤ 1
  rw [RCLike.norm_ofReal]
  dsimp [binarySign]
  split_ifs <;> norm_num

private noncomputable def binaryDualEmbedding :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤) :=
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  let Φ₀ : lp (fun _ : ℕ ↦ 𝕜) 2 → lp (fun _ : ℕ ↦ 𝕜) ⊤ → 𝕜 := fun c x ↦
    Filter.limUnder 𝒰 fun N ↦ binaryAve N c x
  have hten : ∀ c x, Filter.Tendsto (fun N ↦ binaryAve N c x) 𝒰 (𝓝 (Φ₀ c x)) := fun c x ↦ by
    obtain ⟨z, _, hz⟩ :=
      (isCompact_closedBall (0 : 𝕜) (‖c‖ * ‖x‖)).ultrafilter_le_nhds'
        (𝒰.map fun N ↦ binaryAve N c x)
        (Ultrafilter.mem_map.mpr <| Filter.univ_mem' fun N ↦ by
          rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
          exact norm_binaryAve_le N c x)
    exact tendsto_nhds_limUnder ⟨z, hz⟩
  have hbound : ∀ (c : lp (fun _ : ℕ ↦ 𝕜) 2) (x : lp (fun _ : ℕ ↦ 𝕜) ⊤),
      ‖Φ₀ c x‖ ≤ ‖c‖ * ‖x‖ := fun c x ↦
    le_of_tendsto (hten c x).norm <| Filter.Eventually.of_forall fun N ↦ norm_binaryAve_le N c x
  let Φlin : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤) :=
    { toFun := fun c ↦ LinearMap.mkContinuous
        { toFun := fun x ↦ Φ₀ c x
          map_add' := fun x₁ x₂ ↦ by
            have heq : (fun N ↦ binaryAve N c (x₁ + x₂)) =
                fun N ↦ binaryAve N c x₁ + binaryAve N c x₂ := funext fun N ↦ by
              dsimp [binaryAve]
              rw [← smul_add]
              congr 1
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              change (x₁ j + x₂ j) * _ = _
              rw [add_mul]
            exact ((hten c x₁).add (hten c x₂)).congr (congrFun heq.symm) |>.limUnder_eq
          map_smul' := fun a x ↦ by
            have heq : (fun N ↦ binaryAve N c (a • x)) =
                fun N ↦ a * binaryAve N c x := funext fun N ↦ by
              dsimp [binaryAve]
              rw [mul_smul_comm]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              change (a * x j) * _ = _
              rw [mul_assoc]
            simpa only [RingHom.id_apply, smul_eq_mul] using
              ((hten c x).const_mul a).congr (congrFun heq.symm) |>.limUnder_eq }
        ‖c‖ (hbound c)
      map_add' := fun c₁ c₂ ↦ ContinuousLinearMap.ext fun x ↦ by
        have heq : (fun N ↦ binaryAve N (c₁ + c₂) x) =
            fun N ↦ binaryAve N c₁ x + binaryAve N c₂ x := funext fun N ↦ by
          dsimp [binaryAve]
          rw [← smul_add]
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          change _ * (c₁ n + c₂ n) = _
          rw [mul_add]
        exact ((hten c₁ x).add (hten c₂ x)).congr (congrFun heq.symm) |>.limUnder_eq
      map_smul' := fun a c ↦ ContinuousLinearMap.ext fun x ↦ by
        have heq : (fun N ↦ binaryAve N (a • c) x) =
            fun N ↦ a * binaryAve N c x := funext fun N ↦ by
          dsimp [binaryAve]
          rw [mul_smul_comm]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          trans x j * ∑ n ∈ Finset.range N, a * (((binarySign n j : ℝ) : 𝕜) * c n)
          · congr 1
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            change _ * (a * c n) = _
            ring
          · rw [← Finset.mul_sum]
            ring
        change Φ₀ (a • c) x = a * Φ₀ c x
        exact ((hten c x).const_mul a).congr (congrFun heq.symm) |>.limUnder_eq }
  Φlin.mkContinuous 1 fun c ↦ by
    rw [one_mul]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg c) (hbound c)

private lemma norm_binaryDualEmbedding_single_ge (k : ℕ) :
    1 ≤ ‖binaryDualEmbedding (𝕜 := 𝕜) (lp.single 2 k 1)‖ := by
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have hev : ∀ᶠ N in (𝒰 : Filter ℕ),
      binaryAve N (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1) (binaryVec (𝕜 := 𝕜) k) = 1 :=
    (Ultrafilter.of_le atTop) <| Filter.eventually_atTop.mpr ⟨k + 1, fun N hN ↦ by
      have hterm : ∀ j ∈ Finset.range (2 ^ N),
          binaryVec (𝕜 := 𝕜) k j * ∑ n ∈ Finset.range N,
            ((binarySign n j : ℝ) : 𝕜) * (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1) n = 1 := by
        intro j _
        rw [Finset.sum_eq_single k]
        · simp only [lp.single_apply_self, mul_one, binaryVec]
          exact binarySign_sq k j
        · intro n _ hnk
          simp [lp.single_apply, hnk]
        · intro hmem
          exact False.elim (hmem (Finset.mem_range.mpr hN))
      have hsum_eq : ∑ j ∈ Finset.range (2 ^ N),
          binaryVec (𝕜 := 𝕜) k j * ∑ n ∈ Finset.range N,
            ((binarySign n j : ℝ) : 𝕜) * (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1) n =
          ∑ _j ∈ Finset.range (2 ^ N), (1 : 𝕜) :=
        Finset.sum_congr rfl hterm
      change ((2 : ℝ) ^ N)⁻¹ • ∑ j ∈ Finset.range (2 ^ N),
        binaryVec (𝕜 := 𝕜) k j * ∑ n ∈ Finset.range N,
          ((binarySign n j : ℝ) : 𝕜) * (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1) n = 1
      rw [hsum_eq, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_pow, Nat.cast_ofNat,
        inv_mul_cancel₀ (by positivity), one_smul]⟩
  have hlim : binaryDualEmbedding (𝕜 := 𝕜) (lp.single 2 k 1) (binaryVec (𝕜 := 𝕜) k) = 1 :=
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limUnder_eq
  calc (1 : ℝ) = ‖binaryDualEmbedding (𝕜 := 𝕜) (lp.single 2 k 1) (binaryVec (𝕜 := 𝕜) k)‖ := by
        rw [hlim, norm_one]
    _ ≤ ‖binaryDualEmbedding (𝕜 := 𝕜) (lp.single 2 k 1)‖ * ‖binaryVec (𝕜 := 𝕜) k‖ :=
        (binaryDualEmbedding (𝕜 := 𝕜) (lp.single 2 k 1)).le_opNorm _
    _ ≤ ‖binaryDualEmbedding (𝕜 := 𝕜) (lp.single 2 k 1)‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_binaryVec_le (𝕜 := 𝕜) k) (norm_nonneg _)
    _ = ‖binaryDualEmbedding (𝕜 := 𝕜) (lp.single 2 k 1)‖ := mul_one _

private lemma tendsto_eval_lp_two_single (g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :
    Tendsto (fun k : ℕ ↦ g (lp.single 2 k 1)) atTop (𝓝 0) := by
  have hsum : Summable fun k : ℕ ↦ ‖g (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1)‖ ^ 2 := by
    refine summable_of_sum_le (c := ‖g‖ ^ 2) (fun _ ↦ sq_nonneg _) fun s ↦ ?_
    let x : lp (fun _ : ℕ ↦ 𝕜) 2 :=
      ∑ k ∈ s, (starRingEnd 𝕜 (g (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1))) • lp.single 2 k 1
    have hgx : g x = ((∑ k ∈ s, ‖g (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1)‖ ^ 2 : ℝ) : 𝕜) := by
      simp only [x, map_sum, map_smul, smul_eq_mul, RCLike.conj_mul, RCLike.ofReal_pow]
    have hxnorm : ‖x‖ ^ 2 = ∑ k ∈ s, ‖g (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1)‖ ^ 2 := by
      have heq : x = ∑ k ∈ s, lp.single 2 k (starRingEnd 𝕜 (g (lp.single 2 k 1))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ext j
        rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, lp.single_apply, smul_eq_mul]
        by_cases h : j = k <;> simp [h]
      rw [heq, lp.norm_sum_single_sq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.norm_conj]
    have hle : ∑ k ∈ s, ‖g (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1)‖ ^ 2 ≤ ‖g‖ * ‖x‖ := by
      have h1 : (∑ k ∈ s, ‖g (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1)‖ ^ 2) = ‖g x‖ := by
        rw [hgx, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact h1 ▸ g.le_opNorm x
    have hle2 : (∑ k ∈ s, ‖g (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1)‖ ^ 2) ^ 2 ≤
        ‖g‖ ^ 2 * ∑ k ∈ s, ‖g (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1)‖ ^ 2 := by
      calc (∑ k ∈ s, ‖g (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1)‖ ^ 2) ^ 2
          ≤ (‖g‖ * ‖x‖) ^ 2 := by
            gcongr
        _ = ‖g‖ ^ 2 * ‖x‖ ^ 2 := by ring
        _ = ‖g‖ ^ 2 * ∑ k ∈ s, ‖g (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1)‖ ^ 2 := by rw [hxnorm]
    by_cases h0 : (∑ k ∈ s, ‖g (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1)‖ ^ 2) = 0
    · rw [h0]; exact sq_nonneg _
    · have hpos : 0 < ∑ k ∈ s, ‖g (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1)‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm h0)
      exact le_of_mul_le_mul_right (by simpa [pow_two, mul_comm] using hle2) hpos
  have h0 : Tendsto (fun k : ℕ ↦ ‖g (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1)‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using hsum.tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp h0
  rw [Real.sqrt_zero] at h1
  exact h1.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- **Hasumi--Seever theorem (part 2)**: if a Banach space `Y` has the metric extension
property, then `Y^*` has the metric lifting property if and only if `Y` is finite-dimensional
(`main.tex:307`). Note that `[CompleteSpace Y]` is mathematically essential: the incomplete normed
space `c₀₀(ℕ, ℝ)` satisfies `HasMetricExtensionProperty` by Baire category on complete domains,
yet has dual `ℓ₁(ℕ, ℝ)` with metric lifting despite being infinite-dimensional. -/
theorem hasMetricLiftingProperty_strongDual_iff_finiteDimensional
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (hY : HasMetricExtensionProperty 𝕜 Y) :
    HasMetricLiftingProperty 𝕜 (StrongDual 𝕜 Y) ↔ FiniteDimensional 𝕜 Y := by
  constructor
  · intro hYstar
    by_contra hinf
    have hYinj : NormedSpace.IsLambdaInjective 𝕜 1 Y :=
      (NormedSpace.isLambdaInjective_one_iff_hasMetricExtensionProperty 𝕜 Y).mpr hY
    obtain ⟨J⟩ := NormedSpace.exists_linearIsometry_lp_infty_of_isLambdaInjective_one hinf hYinj
    obtain ⟨R, hRJ, _⟩ :=
      (NormedSpace.isLambdaInjective_lp_infty 𝕜 ℕ).exists_extension_of_linearIsometry J
        (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤))
    let Φ := binaryDualEmbedding (𝕜 := 𝕜)
    let ψ : ℕ → StrongDual 𝕜 Y := fun k ↦ (Φ (lp.single 2 k 1)).comp R
    have hψ_norm : ∀ k : ℕ, 1 ≤ ‖ψ k‖ := fun k ↦ by
      have hpre : (precomp 𝕜 J.toContinuousLinearMap) (ψ k) = Φ (lp.single 2 k 1) := by
        ext z
        change (Φ (lp.single 2 k 1)) (R (J z)) = Φ (lp.single 2 k 1) z
        rw [hRJ z, ContinuousLinearMap.id_apply]
      calc (1 : ℝ) ≤ ‖Φ (lp.single 2 k 1)‖ := norm_binaryDualEmbedding_single_ge (𝕜 := 𝕜) k
        _ = ‖(precomp 𝕜 J.toContinuousLinearMap) (ψ k)‖ := by rw [hpre]
        _ ≤ ‖precomp 𝕜 J.toContinuousLinearMap‖ * ‖ψ k‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖ψ k‖ := mul_le_mul_of_nonneg_right
            ((norm_precomp_le _).trans J.norm_toContinuousLinearMap_le) (norm_nonneg _)
        _ = ‖ψ k‖ := one_mul _
    let Q := NormedSpace.fromLpOneUnitBall 𝕜 (StrongDual 𝕜 Y)
    let K := LinearMap.ker Q.toLinearMap
    have : IsClosed (K : Set (lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 Y) 1 ↦ 𝕜) 1)) :=
      (isClosed_singleton (x := (0 : StrongDual 𝕜 Y))).preimage Q.continuous
    let qEquiv := fromLpOneUnitBall_quotientEquiv (𝕜 := 𝕜) (StrongDual 𝕜 Y)
    obtain ⟨S, hSlift, _⟩ := (hasMetricLiftingProperty_iff _ _).mp hYstar
      (lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 Y) 1 ↦ 𝕜) 1) K
      qEquiv.symm.toLinearIsometry.toContinuousLinearMap zero_lt_one
    have hQS : Q ∘L S = ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 Y) := by
      ext f y
      have hmk : K.mkQL (S f) = qEquiv.symm f := DFunLike.congr_fun hSlift f
      have hq : qEquiv (K.mkQL (S f)) = f := by rw [hmk, qEquiv.apply_symm_apply]
      change Q (S f) y = f y
      exact congrArg (fun φ : StrongDual 𝕜 Y ↦ φ y) hq
    let A : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜]
        lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 Y) 1 ↦ 𝕜) 1 :=
      S.comp ((precomp 𝕜 R).comp Φ)
    have hA_weak : Tendsto (fun k ↦ toWeakSpace 𝕜 _ (S (ψ k))) atTop (𝓝 0) := by
      change Tendsto (fun k ↦ toWeakSpace 𝕜 _ (A (lp.single 2 k 1))) atTop
        (𝓝 (toWeakSpace 𝕜 _ 0))
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      simpa [A, ψ] using tendsto_eval_lp_two_single (f.comp A)
    have hS_norm : Tendsto (fun k ↦ S (ψ k)) atTop (𝓝 0) :=
      lp.tendsto_of_tendsto_toWeakSpace_one hA_weak
    have hψ_tend : Tendsto ψ atTop (𝓝 0) := by
      have hQ0 : Tendsto (fun k ↦ Q (S (ψ k))) atTop (𝓝 (Q 0)) :=
        (Q.continuous.tendsto 0).comp hS_norm
      simpa only [map_zero, show ∀ k, Q (S (ψ k)) = ψ k from fun k ↦
        DFunLike.congr_fun hQS (ψ k)] using hQ0
    obtain ⟨k, hk⟩ :=
      (hψ_tend.norm.eventually (gt_mem_nhds (by simp : ‖(0 : StrongDual 𝕜 Y)‖ < 1))).exists
    have hnorm0 : ‖ψ k‖ < 1 := hk
    linarith [hψ_norm k]
  · intro _
    obtain ⟨d, ⟨e₀⟩⟩ := exists_lpOne_equiv_strongDual_of_finiteDimensional_mep (𝕜 := 𝕜) hY
    let e : lp (fun _ : ULift.{max u v} (Fin d) ↦ 𝕜) 1 ≃ₗᵢ[𝕜] StrongDual 𝕜 Y :=
      (lpOneEquivCongr (𝕜 := 𝕜) (Equiv.ulift : ULift.{max u v} (Fin d) ≃ Fin d)).trans e₀
    exact hasMetricLiftingProperty_of_linearIsometryEquiv e
      (NormedSpace.hasMetricLiftingProperty_lp_one 𝕜 (ULift.{max u v} (Fin d)))

private lemma snumber_comp_linearIsometryEquiv
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [NormedAddCommGroup C] [NormedSpace 𝕜 C]
    (gA : (A →L[𝕜] C) → ℝ≥0) (gB : (B →L[𝕜] C) → ℝ≥0) (T : B →L[𝕜] C) (e : A ≃ₗᵢ[𝕜] B)
    (h1 : gA (T.comp e.toLinearIsometry.toContinuousLinearMap) ≤
      gB T * ‖e.toLinearIsometry.toContinuousLinearMap‖₊)
    (h2 : ∀ S : A →L[𝕜] C, gB (S.comp e.symm.toLinearIsometry.toContinuousLinearMap) ≤
      gA S * ‖e.symm.toLinearIsometry.toContinuousLinearMap‖₊) :
    gA (T.comp e.toLinearIsometry.toContinuousLinearMap) = gB T := by
  refine le_antisymm ?_ ?_
  · exact h1.trans (mul_le_of_le_one_right bot_le (by exact_mod_cast
      e.toLinearIsometry.norm_toContinuousLinearMap_le))
  · have heq : T = (T.comp e.toLinearIsometry.toContinuousLinearMap).comp
        e.symm.toLinearIsometry.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun b ↦ by simp
    conv_lhs => rw [heq]
    exact (h2 _).trans (mul_le_of_le_one_right bot_le (by exact_mod_cast
      e.symm.toLinearIsometry.norm_toContinuousLinearMap_le))

/-- **Hasumi--Seever $s$-number collapse (Remark 2.7, `main.tex:308`)**: if `E : Type v` has
the metric lifting property and `F : Type w` is finite-dimensional with the metric extension
property, then `δₙ(T^*) = aₙ(T^*) = cₙ(T^*)` for every `T : E →L[𝕜] F` and `n : ℕ`. -/
theorem snumber_precomp_collapse_of_lifting_of_finiteDimensional_extension
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (hE : HasMetricLiftingProperty 𝕜 E) (hF : HasMetricExtensionProperty 𝕜 F)
    (T : E →L[𝕜] F) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).kolmogorovNumber n =
      (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).singularValue n ∧
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).singularValue n =
      (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).gelfandNumber n := by
  obtain ⟨d, ⟨e₀⟩⟩ := exists_lpOne_equiv_strongDual_of_finiteDimensional_mep (𝕜 := 𝕜) hF
  let e : lp (fun _ : ULift.{max u v} (Fin d) ↦ 𝕜) 1 ≃ₗᵢ[𝕜] StrongDual 𝕜 F :=
    (lpOneEquivCongr (𝕜 := 𝕜) (Equiv.ulift : ULift.{max u v} (Fin d) ≃ Fin d)).trans e₀
  let Tstar : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E := precomp 𝕜 T
  let T' : lp (fun _ : ULift.{max u v} (Fin d) ↦ 𝕜) 1 →L[𝕜] StrongDual 𝕜 E :=
    Tstar.comp e.toLinearIsometry.toContinuousLinearMap
  have hk : T'.kolmogorovNumber n = Tstar.kolmogorovNumber n :=
    snumber_comp_linearIsometryEquiv (·.kolmogorovNumber n) (·.kolmogorovNumber n) Tstar e
      (ContinuousLinearMap.kolmogorovNumber_comp_le_right Tstar _ n)
      fun S ↦ ContinuousLinearMap.kolmogorovNumber_comp_le_right S _ n
  have ha : T'.singularValue n = Tstar.singularValue n :=
    snumber_comp_linearIsometryEquiv (·.singularValue n) (·.singularValue n) Tstar e
      (ContinuousLinearMap.singularValue_comp_le_right Tstar _ n)
      fun S ↦ ContinuousLinearMap.singularValue_comp_le_right S _ n
  have hg : T'.gelfandNumber n = Tstar.gelfandNumber n :=
    snumber_comp_linearIsometryEquiv (·.gelfandNumber n) (·.gelfandNumber n) Tstar e
      (ContinuousLinearMap.gelfandNumber_comp_le_right Tstar _ n)
      fun S ↦ ContinuousLinearMap.gelfandNumber_comp_le_right S _ n
  refine ⟨?_, ?_⟩
  · rw [← hk, ← ha]
    exact (ContinuousLinearMap.singularValue_eq_kolmogorovNumber_lp_one T' n).symm
  · rw [← ha, ← hg]
    exact ContinuousLinearMap.singularValue_eq_gelfandNumber_of_hasMetricExtensionProperty
      (hasMetricExtensionProperty_strongDual_of_hasMetricLiftingProperty hE) T' n
end HasumiSeever

section RefinedSchauder
variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Refined version of Schauder's theorem**: `T : E →L[𝕜] F` between Banach spaces is compact
iff `τₙ(T) → 0`, and `τₙ(T^*) = τₙ(T)` for all `n`. -/
theorem refined_schauder_theorem (T : E →L[𝕜] F) :
    (IsCompactOperator T ↔ Tendsto (fun n ↦ (T.symmApproxNumber n : ℝ)) atTop (nhds 0)) ∧
      ∀ n : ℕ, (precomp 𝕜 T :
        StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).symmApproxNumber n = T.symmApproxNumber n :=
  ⟨ContinuousLinearMap.isCompactOperator_iff_tendsto_symmApproxNumber T,
    ContinuousLinearMap.symmApproxNumber_precomp T⟩
end RefinedSchauder
end Papers.arxiv_2306_03629
