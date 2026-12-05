module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suddhasattwa Das, "The categorical basis of
   dynamical entropy", arXiv:2301.09205, https://arxiv.org/abs/2301.09205, DOI:
   https://doi.org/10.1007/s10485-024-09763-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Papers.arxiv_2301_09205.CoverEntropyBridges
public import Papers.arxiv_2301_09205.EntanglementNetwork

/-!
# Exponential Growth Rate Functors and Three-Vertex Entanglement Network (`arXiv:2301.09205`)

This module formalizes the exponential growth rate functors on `RatesCat`, Fekete
submultiplicativity coincidence and convergence for open covers, the non-monotonicity
counterexample for `logRateSeq` on $[0, 1]$, and the three-vertex entanglement network establishing
Equation `(24)` in `RatesCat` and sixfold colimit equality in `EReal` of `arXiv:2301.09205`
(*The categorical basis of dynamical entropy* by Suddhasattwa Das).

## Main declarations

- `logLimSupFunctor`, `logLimInfFunctor`, `logLimInfToSup`,
  `logLimInfFunctor_coverEntropyFunctor_eq_logLimSupFunctor`,
  `coverEntropyFunctor_comp_logLimInfFunctor_eq`, `tendsto_covNumNat_log_div`: upper and lower
  exponential growth rate functors into `EReal`, Fekete coincidence, and limit convergence.
- `logRateSeq`, `not_monotone_logRateSeq_twoBallUnitIntervalCover`,
  `iSup_logRateSeq_succ_ne_logLimSupFunctor_twoBallUnitIntervalCover`: pointwise logarithmic rate
  sequence and compact diameter-$1$ non-monotonicity witness on `Set.Icc (0 : ℝ) 1`.
- `entropyFin3Quiver`, `nonempty_path_entropyFin3Quiver`, `entropyVertexCat`,
  `entropyVertexFunctor`, `entropyEdgeZeroToOne`, `entropyEdgeOneToTwo`,
  `entropyEdgeTwoToZero`, `entropyEdgeTwoToOne`, `entropyNetworkEdge`,
  `colimit_entropyVertexFunctor_eq`: strongly connected three-vertex entanglement network.
- `instIsThinRatesCat`, `ratesCat_eq_of_iso`, `colimit_pressureOneUnitFunctor_eq`,
  `colimit_ratesCat_pressure_eq`, `colimit_coverEntropyFunctor_eq_colimit_pressureTwoFunctor`,
  `colimit_coverEntropyFunctor_eq_colimit_pressureThreeFunctor`,
  `colimit_pressureTwoFunctor_eq_colimit_pressureThreeFunctor`, `colimit_sixfold_entropy_eq`:
  Equation `(24)` in `RatesCat` and sixfold colimit equality in `EReal`.

## Source correspondence

Corresponds to `2023_09_24_ec.tex`:

- Section 6 exponential growth rate functors (lines 647–659): `logLimSupFunctor`,
  `logLimInfFunctor`, `logLimInfToSup`, `logRateSeq`, `tendsto_covNumNat_log_div`,
  `not_monotone_logRateSeq_twoBallUnitIntervalCover`,
  `iSup_logRateSeq_succ_ne_logLimSupFunctor_twoBallUnitIntervalCover`.
- Equation `(23)`, Table 1, and Equation `(24)` via Theorem 5 and Theorem 7
  (`\label{thm:entangle}`,
  lines 641–685): `entropyFin3Quiver`, `entropyEdgeZeroToOne`, `entropyEdgeOneToTwo`,
  `entropyEdgeTwoToZero`, `entropyEdgeTwoToOne`, `colimit_pressureOneUnitFunctor_eq`,
  `colimit_ratesCat_pressure_eq`, `colimit_coverEntropyFunctor_eq_colimit_pressureTwoFunctor`,
  `colimit_coverEntropyFunctor_eq_colimit_pressureThreeFunctor`, `colimit_sixfold_entropy_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2301_09205

open CategoryTheory Set Filter Dynamics
open scoped ENNReal Topology Papers.arxiv_2301_09205

/-! ### Exponential growth rate functors and `LogRate` monotonicity counterexample -/

section LogGrowthFunctors

/-- Upper exponential growth rate functor $\overline{\mathrm{LogLim}} : \mathrm{RatesCat} \to
\overline{\mathbb{R}}$ sending a complexity sequence $r$ to `ExpGrowth.expGrowthSup r.obj`. -/
noncomputable def logLimSupFunctor : RatesCat ⥤ EReal where
  obj r := ExpGrowth.expGrowthSup r.obj
  map η := homOfLE (ExpGrowth.expGrowthSup_monotone fun n ↦ leOfHom (η.app n))

/-- Definitional unfolding of `logLimSupFunctor`. -/
theorem logLimSupFunctor_def :
    logLimSupFunctor =
      { obj := fun r ↦ ExpGrowth.expGrowthSup r.obj
        map := fun η ↦ homOfLE (ExpGrowth.expGrowthSup_monotone fun n ↦ leOfHom (η.app n)) } := rfl

@[simp, grind =] theorem logLimSupFunctor_obj (r : RatesCat) :
    logLimSupFunctor.obj r = ExpGrowth.expGrowthSup r.obj := rfl

/-- Lower exponential growth rate functor $\underline{\mathrm{LogLim}} : \mathrm{RatesCat} \to
\overline{\mathbb{R}}$ sending a complexity sequence $r$ to `ExpGrowth.expGrowthInf r.obj`. -/
noncomputable def logLimInfFunctor : RatesCat ⥤ EReal where
  obj r := ExpGrowth.expGrowthInf r.obj
  map η := homOfLE (ExpGrowth.expGrowthInf_monotone fun n ↦ leOfHom (η.app n))

/-- Definitional unfolding of `logLimInfFunctor`. -/
theorem logLimInfFunctor_def :
    logLimInfFunctor =
      { obj := fun r ↦ ExpGrowth.expGrowthInf r.obj
        map := fun η ↦ homOfLE (ExpGrowth.expGrowthInf_monotone fun n ↦ leOfHom (η.app n)) } := rfl

@[simp, grind =] theorem logLimInfFunctor_obj (r : RatesCat) :
    logLimInfFunctor.obj r = ExpGrowth.expGrowthInf r.obj := rfl

/-- Natural transformation `logLimInfFunctor ⟶ logLimSupFunctor` expressing `liminf ≤ limsup`. -/
noncomputable def logLimInfToSup : logLimInfFunctor ⟶ logLimSupFunctor where
  app _ := homOfLE ExpGrowth.expGrowthInf_le_expGrowthSup

/-- Definitional unfolding of `logLimInfToSup`. -/
theorem logLimInfToSup_def :
    logLimInfToSup = { app := fun _ ↦ homOfLE ExpGrowth.expGrowthInf_le_expGrowthSup } := rfl

@[simp, grind =] theorem logLimInfToSup_app (r : RatesCat) :
    logLimInfToSup.app r = homOfLE ExpGrowth.expGrowthInf_le_expGrowthSup := rfl

section OpenCoverFeketeBridge

/-- On any open cover `α`, `logLimSupFunctor` of `(coverEntropyFunctor hT).obj α` equals
`akmCoverEntropy T Set.univ α.sets`. -/
theorem logLimSupFunctor_coverEntropyFunctor_obj {Ω : Type*} [TopologicalSpace Ω] {T : Ω → Ω}
    (hT : Continuous T) (α : OpenCover Ω) :
    logLimSupFunctor.obj ((coverEntropyFunctor hT).obj α) =
      akmCoverEntropy T Set.univ α.sets := by
  rw [logLimSupFunctor_obj, akmCoverEntropy_def]; rfl

/-- On any open cover `α`, `logLimInfFunctor` of `(coverEntropyFunctor hT).obj α` equals
`akmCoverEntropyInf T Set.univ α.sets`. -/
theorem logLimInfFunctor_coverEntropyFunctor_obj {Ω : Type*} [TopologicalSpace Ω] {T : Ω → Ω}
    (hT : Continuous T) (α : OpenCover Ω) :
    logLimInfFunctor.obj ((coverEntropyFunctor hT).obj α) =
      akmCoverEntropyInf T Set.univ α.sets := by
  rw [logLimInfFunctor_obj, akmCoverEntropyInf_def]; rfl

/-- By Fekete submultiplicativity on `Set.univ`, lower and upper exponential growth rates of open
cover complexity coincide for every open cover `α`. -/
theorem logLimInfFunctor_coverEntropyFunctor_eq_logLimSupFunctor {Ω : Type*} [TopologicalSpace Ω]
    {T : Ω → Ω} (hT : Continuous T) (α : OpenCover Ω) :
    logLimInfFunctor.obj ((coverEntropyFunctor hT).obj α) =
      logLimSupFunctor.obj ((coverEntropyFunctor hT).obj α) := by
  rw [logLimInfFunctor_coverEntropyFunctor_obj, logLimSupFunctor_coverEntropyFunctor_obj]
  exact akmCoverEntropyInf_eq_akmCoverEntropy (Set.mapsTo_univ T _) α.sets

/-- Functorial equality `coverEntropyFunctor hT ⋙ logLimInfFunctor = coverEntropyFunctor hT ⋙
logLimSupFunctor` for any continuous self-map `T`. -/
theorem coverEntropyFunctor_comp_logLimInfFunctor_eq {Ω : Type*} [TopologicalSpace Ω] {T : Ω → Ω}
    (hT : Continuous T) :
    coverEntropyFunctor hT ⋙ logLimInfFunctor = coverEntropyFunctor hT ⋙ logLimSupFunctor :=
  CategoryTheory.Functor.ext
    (fun α ↦ logLimInfFunctor_coverEntropyFunctor_eq_logLimSupFunctor hT α)
    fun _ _ _ ↦ Subsingleton.elim _ _

/-- On any compact nonempty topological space `Ω`, the normalized logarithmic covering numbers
$\frac{1}{n} \log \mathrm{CovNum}(\alpha^{(n)})$ converge as $n \to \infty$ in `EReal` to
`logLimSupFunctor.obj ((coverEntropyFunctor hT).obj α)`. -/
theorem tendsto_covNumNat_log_div {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    {T : Ω → Ω} (hT : Continuous T) (α : OpenCover Ω) :
    Tendsto
      (fun n : ℕ ↦ ((Real.log ((covNumNatFunctor Ω).obj
        ((dynOpenCover hT).obj (n, α)) : ℝ) / (n : ℝ) : ℝ) : EReal))
      atTop (𝓝 (logLimSupFunctor.obj ((coverEntropyFunctor hT).obj α))) := by
  have hC := subcoverMincard_lt_top_of_isCompact isCompact_univ α.isOpenCover_univ
  have htend := EReal.tendsto_coe.mpr
    (tendsto_akmLogSubcoverSeq_div Set.univ_nonempty (Set.mapsTo_univ T _) hC)
  rw [logLimSupFunctor_coverEntropyFunctor_obj,
    akmCoverEntropy_eq_sInf Set.univ_nonempty (Set.mapsTo_univ T _) hC]
  refine htend.congr fun n ↦ ?_
  rw [akmLogSubcoverSeq_apply, covNumNatFunctor_obj, sets_dynOpenCover_obj]

end OpenCoverFeketeBridge

/-- Pointwise logarithmic rate sequence $n \mapsto (\log r_n) / n$ in `EReal` associated to an
object `r : RatesCat`. -/
noncomputable def logRateSeq (r : RatesCat) (n : ℕ) : EReal :=
  ENNReal.log (r.obj n) / (n : EReal)

/-- Definitional unfolding of `logRateSeq`. -/
theorem logRateSeq_def (r : RatesCat) :
    logRateSeq r = fun n : ℕ ↦ ENNReal.log (r.obj n) / (n : EReal) := rfl

@[simp, grind =]
theorem logRateSeq_apply (r : RatesCat) (n : ℕ) :
    logRateSeq r n = ENNReal.log (r.obj n) / (n : EReal) := rfl

section LogRateCounterexample

private lemma sets_twoBallUnitIntervalCover :
    twoBallUnitIntervalCover.sets =
      {Metric.ball (0 : Set.Icc (0 : ℝ) 1) (3 / 5),
        Metric.ball (1 : Set.Icc (0 : ℝ) 1) (3 / 5)} := rfl

private lemma subcoverMincard_twoBallUnitIntervalCover_eq_two :
    subcoverMincard (Set.univ : Set (Set.Icc (0 : ℝ) 1)) twoBallUnitIntervalCover.sets = 2 := by
  classical
  let b₀ : Set (Set.Icc (0 : ℝ) 1) := Metric.ball (0 : Set.Icc (0 : ℝ) 1) (3 / 5)
  let b₁ : Set (Set.Icc (0 : ℝ) 1) := Metric.ball (1 : Set.Icc (0 : ℝ) 1) (3 / 5)
  have hb0_zero : (0 : Set.Icc (0 : ℝ) 1) ∈ b₀ := Metric.mem_ball_self (by norm_num)
  have hb1_zero : (0 : Set.Icc (0 : ℝ) 1) ∉ b₁ := by
    rw [Metric.mem_ball]; change ¬ |(0 : ℝ) - 1| < 3 / 5; norm_num
  have hb0_one : (1 : Set.Icc (0 : ℝ) 1) ∉ b₀ := by
    rw [Metric.mem_ball]; change ¬ |(1 : ℝ) - 0| < 3 / 5; norm_num
  have hb_ne : b₀ ≠ b₁ := fun h ↦ hb1_zero (h ▸ hb0_zero)
  refine le_antisymm ?_ ?_
  · let G : Finset (Set (Set.Icc (0 : ℝ) 1)) := {b₀, b₁}
    have hGC : (G : Set (Set (Set.Icc (0 : ℝ) 1))) ⊆ twoBallUnitIntervalCover.sets := fun U hU ↦ by
      rw [sets_twoBallUnitIntervalCover]; simpa [G, b₀, b₁] using hU
    have hcov : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ⊆ ⋃ A ∈ G, A := fun x hx ↦ by
      have hx_cov := isSetCover_iff.mp twoBallUnitIntervalCover.isSetCover_univ hx
      rw [sets_twoBallUnitIntervalCover] at hx_cov
      rcases Set.mem_sUnion.mp hx_cov with ⟨U, hU, hxU⟩
      exact Set.mem_iUnion₂.mpr ⟨U, by simpa [G, b₀, b₁] using hU, hxU⟩
    exact (subcoverMincard_le_card hGC hcov).trans_eq (by simp [G, Finset.card_pair hb_ne])
  · obtain ⟨G, hGC, hcov, hcard⟩ := (subcoverMincard_finite_iff _ _).mp
      (subcoverMincard_lt_top_of_isCompact isCompact_univ twoBallUnitIntervalCover.isOpenCover_univ)
    rw [sets_twoBallUnitIntervalCover] at hGC
    obtain ⟨A₀, hA₀G, h0A₀⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ (0 : Set.Icc (0 : ℝ) 1)))
    obtain ⟨A₁, hA₁G, h1A₁⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ (1 : Set.Icc (0 : ℝ) 1)))
    have hA₀_eq : A₀ = b₀ := by
      rcases hGC hA₀G with rfl | h0; · rfl
      rw [Set.mem_singleton_iff.mp h0] at h0A₀; exact False.elim (hb1_zero h0A₀)
    have hA₁_eq : A₁ = b₁ := by
      rcases hGC hA₁G with rfl | h1; · exact False.elim (hb0_one h1A₁)
      exact Set.mem_singleton_iff.mp h1
    have hsub : ({b₀, b₁} : Finset (Set (Set.Icc (0 : ℝ) 1))) ⊆ G := fun U hU ↦ by
      rcases Finset.mem_insert.mp hU with rfl | hU1
      · exact hA₀_eq ▸ hA₀G
      · rw [Finset.mem_singleton.mp hU1]; exact hA₁_eq ▸ hA₁G
    exact (WithTop.coe_le_coe.mpr
      (by simpa [Finset.card_pair hb_ne] using Finset.card_le_card hsub)).trans_eq hcard

private lemma subcoverMincard_dynSetCover_id_twoBall_succ (m : ℕ) :
    subcoverMincard (Set.univ : Set (Set.Icc (0 : ℝ) 1))
      (dynSetCover id twoBallUnitIntervalCover.sets (m + 1)) = 2 := by
  refine le_antisymm ?_ ?_
  · refine ((isCoverRefinement_iff.mpr fun U hU ↦
      ⟨⋂ _ : Fin (m + 1), U, mem_dynSetCover_succ_iff.mpr ⟨fun _ ↦ U, fun _ ↦ hU, by simp⟩,
        Set.subset_iInter fun _ ↦ Subset.rfl⟩).subcoverMincard_le Set.univ).trans_eq
      subcoverMincard_twoBallUnitIntervalCover_eq_two
  · simpa only [dynSetCover_one, subcoverMincard_twoBallUnitIntervalCover_eq_two] using
      subcoverMincard_dynSetCover_monotone id Set.univ twoBallUnitIntervalCover.sets
        (Nat.succ_le_succ (Nat.zero_le m))

/-- Under $T = \mathrm{id}$ on `Set.Icc (0 : ℝ) 1`, every positive iterate $m + 1$ of
`twoBallUnitIntervalCover` has minimal subcover cardinality $2$. -/
theorem covNumNat_dynOpenCover_id_twoBallUnitIntervalCover_succ (m : ℕ) :
    (covNumNatFunctor (Set.Icc (0 : ℝ) 1)).obj
      ((dynOpenCover continuous_id).obj (m + 1, twoBallUnitIntervalCover)) = 2 := by
  rw [covNumNatFunctor_obj, sets_dynOpenCover_obj, subcoverMincard_dynSetCover_id_twoBall_succ m]
  rfl

/-- At horizon $n = 1$ under $T = \mathrm{id}$ on `Set.Icc (0 : ℝ) 1`, `twoBallUnitIntervalCover`
has minimal subcover cardinality $2$. -/
theorem covNumNat_dynOpenCover_id_twoBallUnitIntervalCover_one :
    (covNumNatFunctor (Set.Icc (0 : ℝ) 1)).obj
      ((dynOpenCover continuous_id).obj (1, twoBallUnitIntervalCover)) = 2 :=
  covNumNat_dynOpenCover_id_twoBallUnitIntervalCover_succ 0

/-- At horizon $n = 2$ under $T = \mathrm{id}$ on `Set.Icc (0 : ℝ) 1`, `twoBallUnitIntervalCover`
has minimal subcover cardinality $2$. -/
theorem covNumNat_dynOpenCover_id_twoBallUnitIntervalCover_two :
    (covNumNatFunctor (Set.Icc (0 : ℝ) 1)).obj
      ((dynOpenCover continuous_id).obj (2, twoBallUnitIntervalCover)) = 2 :=
  covNumNat_dynOpenCover_id_twoBallUnitIntervalCover_succ 1

private lemma logRateSeq_twoBall_succ_eq (m : ℕ) :
    logRateSeq ((coverEntropyFunctor continuous_id).obj twoBallUnitIntervalCover) (m + 1) =
      ((Real.log 2 / ((m + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
  rw [logRateSeq_apply, coverEntropyFunctor_obj_obj, subcoverMincard_dynSetCover_id_twoBall_succ m]
  have hlog : ENNReal.log (2 : ℝ≥0∞) = (Real.log 2 : EReal) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.log_ofReal_of_pos zero_lt_two]
  rw [ENat.toENNReal_ofNat, hlog, EReal.coe_div]; rfl

/-- On `Set.Icc (0 : ℝ) 1` with $T = \mathrm{id}$ and `twoBallUnitIntervalCover`, the `logRateSeq`
value at $n = 2$ ($\frac{1}{2} \log 2$) is strictly smaller than at $n = 1$ ($\log 2$). -/
theorem logRateSeq_twoBallUnitIntervalCover_two_lt_one :
    logRateSeq ((coverEntropyFunctor continuous_id).obj twoBallUnitIntervalCover) 2 <
      logRateSeq ((coverEntropyFunctor continuous_id).obj twoBallUnitIntervalCover) 1 := by
  rw [logRateSeq_twoBall_succ_eq 1, logRateSeq_twoBall_succ_eq 0]
  exact EReal.coe_lt_coe_iff.mpr (by linarith [Real.log_pos one_lt_two])

/-- On `Set.Icc (0 : ℝ) 1` with $T = \mathrm{id}$ and `twoBallUnitIntervalCover`, `logRateSeq` is
not monotone in $n$. -/
theorem not_monotone_logRateSeq_twoBallUnitIntervalCover :
    ¬ Monotone (logRateSeq ((coverEntropyFunctor continuous_id).obj twoBallUnitIntervalCover)) :=
  fun hmono ↦ (hmono (by norm_num : 1 ≤ 2)).not_gt logRateSeq_twoBallUnitIntervalCover_two_lt_one

/-- On `Set.Icc (0 : ℝ) 1` with $T = \mathrm{id}$, `logLimSupFunctor` assigns entropy $0$ to
`twoBallUnitIntervalCover`. -/
theorem logLimSupFunctor_twoBallUnitIntervalCover_id_eq_zero :
    logLimSupFunctor.obj
      ((coverEntropyFunctor continuous_id).obj twoBallUnitIntervalCover) = 0 := by
  rw [logLimSupFunctor_obj]
  have hev : ((coverEntropyFunctor continuous_id).obj twoBallUnitIntervalCover).obj =ᶠ[atTop]
      fun _ ↦ (2 : ℝ≥0∞) := eventually_atTop.mpr ⟨1, fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [coverEntropyFunctor_obj_obj, subcoverMincard_dynSetCover_id_twoBall_succ m,
      ENat.toENNReal_ofNat]⟩
  rw [ExpGrowth.expGrowthSup_congr hev]
  exact ExpGrowth.expGrowthSup_const two_ne_zero ENNReal.ofNat_ne_top

/-- On `Set.Icc (0 : ℝ) 1` with $T = \mathrm{id}$ and `twoBallUnitIntervalCover`, the supremum of
`logRateSeq` over $n \ge 1$ differs from `logLimSupFunctor` ($\log 2 \ne 0$). -/
theorem iSup_logRateSeq_succ_ne_logLimSupFunctor_twoBallUnitIntervalCover :
    (⨆ n : ℕ,
      logRateSeq ((coverEntropyFunctor continuous_id).obj twoBallUnitIntervalCover) (n + 1)) ≠
      logLimSupFunctor.obj ((coverEntropyFunctor continuous_id).obj twoBallUnitIntervalCover) := by
  rw [logLimSupFunctor_twoBallUnitIntervalCover_id_eq_zero]
  have hpos : (0 : EReal) <
      logRateSeq ((coverEntropyFunctor continuous_id).obj twoBallUnitIntervalCover) (0 + 1) := by
    rw [logRateSeq_twoBall_succ_eq 0]
    exact EReal.coe_pos.mpr (by simpa using Real.log_pos one_lt_two)
  exact (hpos.trans_le (le_iSup
    (fun n : ℕ ↦
      logRateSeq ((coverEntropyFunctor continuous_id).obj twoBallUnitIntervalCover) (n + 1)) 0)).ne'

end LogRateCounterexample

end LogGrowthFunctors

/-! ### Three-vertex entanglement network and sixfold colimit equality -/

section EntanglementNetwork

/-- `Quiver` structure on `Fin 3` whose arrows are given by `EntropyQuiver`. -/
@[instance_reducible]
def entropyFin3Quiver : Quiver (Fin 3) where
  Hom := EntropyQuiver

/-- Strong connectivity of `Fin 3` under `entropyFin3Quiver`: every ordered pair `(a, b)` of
vertices is joined by a directed path. -/
theorem nonempty_path_entropyFin3Quiver (a b : Fin 3) :
    Nonempty (@Quiver.Path (Fin 3) entropyFin3Quiver a b) := by
  let nilP (i : Fin 3) := @Quiver.Path.nil (Fin 3) entropyFin3Quiver i
  let toP {i j : Fin 3} (e : EntropyQuiver i j) :=
    @Quiver.Hom.toPath (Fin 3) entropyFin3Quiver i j e
  let consP {i j k : Fin 3} (p : @Quiver.Path (Fin 3) entropyFin3Quiver i j)
      (e : EntropyQuiver j k) := @Quiver.Path.cons (Fin 3) entropyFin3Quiver i j k p e
  fin_cases a <;> fin_cases b
  · exact ⟨nilP 0⟩
  · exact ⟨toP .zeroToOne⟩
  · exact ⟨consP (toP .zeroToOne) .oneToTwo⟩
  · exact ⟨consP (toP .oneToTwo) .twoToZero⟩
  · exact ⟨nilP 1⟩
  · exact ⟨toP .oneToTwo⟩
  · exact ⟨toP .twoToZero⟩
  · exact ⟨toP .twoToOne⟩
  · exact ⟨nilP 2⟩

section TypeZeroNetwork

/-- Domain categories at the three vertices of `entropyFin3Quiver`:
vertex `0` is `OpenCover Ω`, vertex `1` is `EpsCat`, and vertex `2` is `EpsCat`. -/
def entropyVertexCat (Ω : Type) [TopologicalSpace Ω] : Fin 3 → Type
  | ⟨0, _⟩ => OpenCover Ω | ⟨1, _⟩ => EpsCat | ⟨_ + 2, _⟩ => EpsCat

/-- Preorder structure on each vertex category `entropyVertexCat Ω v`. -/
instance instPreorderEntropyVertexCat {Ω : Type} [TopologicalSpace Ω] :
    (v : Fin 3) → Preorder (entropyVertexCat Ω v)
  | ⟨0, _⟩ => inferInstanceAs (Preorder (OpenCover Ω))
  | ⟨1, _⟩ => inferInstanceAs (Preorder EpsCat)
  | ⟨_ + 2, _⟩ => inferInstanceAs (Preorder EpsCat)

/-- Vertex functors into `EReal` obtained by post-composing `coverEntropyFunctor`,
`pressureTwoFunctor`, and `pressureThreeFunctor` with any rate-extraction functor
`L : RatesCat ⥤ EReal`. -/
noncomputable def entropyVertexFunctor {Ω : Type} [PseudoMetricSpace Ω] {T : Ω → Ω}
    (hT : Continuous T) (L : RatesCat ⥤ EReal) : (v : Fin 3) → entropyVertexCat Ω v ⥤ EReal
  | ⟨0, _⟩ => coverEntropyFunctor hT ⋙ L
  | ⟨1, _⟩ => pressureTwoFunctor Ω T ⋙ L
  | ⟨_ + 2, _⟩ => pressureThreeFunctor Ω T ⋙ L

/-- Entanglement edge `0 → 1` (`OpenCover Ω` to metric spanning) parameterized by `ℕ` via
`expandedExhaustiveOpenCoverPostRightAdjoint Ω` and `etaCoverToTwo hT` whiskered with `L`. -/
noncomputable def entropyEdgeZeroToOne {Ω : Type} [MetricSpace Ω] [CompactSpace Ω] {T : Ω → Ω}
    (hT : Continuous T) (L : RatesCat ⥤ EReal) :
    EntanglementEdge (coverEntropyFunctor hT ⋙ L) (pressureTwoFunctor Ω T ⋙ L) where
  Param := ℕ
  leftFunctor := exhaustiveUDC Ω ⋙ expandUDC Ω ⋙ iotaUDC Ω
  postRightAdj := expandedExhaustiveOpenCoverPostRightAdjoint Ω
  rightFunctor := (exhaustiveUDC Ω ⋙ expandUDC Ω ⋙ iotaUDC Ω) ⋙
    lebesgueFunctor Ω ⋙ timesEps (49 / 100) (by norm_num)
  entangle := Functor.whiskerLeft (exhaustiveUDC Ω ⋙ expandUDC Ω ⋙ iotaUDC Ω)
    (Functor.whiskerRight (etaCoverToTwo hT) L)

/-- Entanglement edge `1 → 2` (metric spanning to metric separation) parameterized by `EpsCat` via
`PostRightAdjoint.id EpsCat` and `etaTwoThree Ω T` whiskered with `L`. -/
noncomputable def entropyEdgeOneToTwo (Ω : Type) [PseudoMetricSpace Ω] (T : Ω → Ω)
    (L : RatesCat ⥤ EReal) :
    EntanglementEdge (pressureTwoFunctor Ω T ⋙ L) (pressureThreeFunctor Ω T ⋙ L) where
  Param := EpsCat; leftFunctor := 𝟭 EpsCat; rightFunctor := 𝟭 EpsCat
  postRightAdj := PostRightAdjoint.id EpsCat
  entangle := Functor.whiskerLeft (𝟭 EpsCat) (Functor.whiskerRight (etaTwoThree Ω T) L)

/-- Entanglement edge `2 → 0` (metric separation to `OpenCover Ω`) parameterized by `ℕ` via
`(exhaustiveGrainPostRightAdjoint Ω).comp (timesEpsPostRightAdjoint (202 / 100) _)` and
`etaThreeToCoverExhaustive hT` whiskered with `L`. -/
noncomputable def entropyEdgeTwoToZero {Ω : Type} [PseudoMetricSpace Ω] {T : Ω → Ω}
    (hT : Continuous T) (L : RatesCat ⥤ EReal) :
    EntanglementEdge (pressureThreeFunctor Ω T ⋙ L) (coverEntropyFunctor hT ⋙ L) where
  Param := ℕ; rightFunctor := exhaustiveUDC Ω ⋙ iotaUDC Ω
  leftFunctor := (exhaustiveUDC Ω ⋙ grainFunctor Ω) ⋙ timesEps (202 / 100) (by norm_num)
  postRightAdj := (exhaustiveGrainPostRightAdjoint Ω).comp
    (timesEpsPostRightAdjoint (202 / 100) (by norm_num))
  entangle := Functor.whiskerRight (etaThreeToCoverExhaustive hT) L

/-- Direct entanglement edge `2 → 1` (metric separation to halved metric spanning) parameterized
by `EpsCat` via `PostRightAdjoint.id EpsCat` and `etaThreeTwo Ω T` whiskered with `L`. -/
noncomputable def entropyEdgeTwoToOne (Ω : Type) [PseudoMetricSpace Ω] (T : Ω → Ω)
    (L : RatesCat ⥤ EReal) :
    EntanglementEdge (pressureThreeFunctor Ω T ⋙ L) (pressureTwoFunctor Ω T ⋙ L) where
  Param := EpsCat; leftFunctor := 𝟭 EpsCat; postRightAdj := PostRightAdjoint.id _
  rightFunctor := timesEps (1 / 2) (by norm_num)
  entangle := Functor.whiskerLeft (𝟭 EpsCat) (Functor.whiskerRight (etaThreeTwo Ω T) L)

/-- Complete assignment of `EntanglementEdge`s to the arrows of `entropyFin3Quiver`. -/
noncomputable def entropyNetworkEdge {Ω : Type} [MetricSpace Ω] [CompactSpace Ω] {T : Ω → Ω}
    (hT : Continuous T) (L : RatesCat ⥤ EReal) {i j : Fin 3}
    (e : @Quiver.Hom (Fin 3) entropyFin3Quiver i j) :
    EntanglementEdge (entropyVertexFunctor hT L i) (entropyVertexFunctor hT L j) :=
  match e with
  | .zeroToOne => entropyEdgeZeroToOne hT L | .oneToTwo => entropyEdgeOneToTwo Ω T L
  | .twoToZero => entropyEdgeTwoToZero hT L | .twoToOne => entropyEdgeTwoToOne Ω T L

/-- Colimit equality across all vertices of `entropyFin3Quiver` for any functor
`L : RatesCat ⥤ EReal`, obtained directly from
`entanglement_colimit_eq_of_stronglyConnected_fin`. -/
theorem colimit_entropyVertexFunctor_eq {Ω : Type} [MetricSpace Ω] [CompactSpace Ω] {T : Ω → Ω}
    (hT : Continuous T) (L : RatesCat ⥤ EReal) (i j : Fin 3) :
    Limits.colimit (entropyVertexFunctor hT L i) =
      Limits.colimit (entropyVertexFunctor hT L j) :=
  @entanglement_colimit_eq_of_stronglyConnected_fin 3 entropyFin3Quiver EReal _ _
    (entropyVertexCat Ω) _ (entropyVertexFunctor hT L) (entropyNetworkEdge hT L)
    nonempty_path_entropyFin3Quiver i j

end TypeZeroNetwork

/-- `RatesCat` (`ℕ ⥤ ℝ≥0∞`) is a thin category: between any two rate sequences there is at most
one natural transformation. -/
scoped instance instIsThinRatesCat : Quiver.IsThin RatesCat := fun _ _ ↦
  ⟨fun _ _ ↦ NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)⟩

/-- Isomorphic objects in `RatesCat` are equal as functors `ℕ ⥤ ℝ≥0∞`. -/
theorem ratesCat_eq_of_iso {R₁ R₂ : RatesCat} (e : R₁ ≅ R₂) : R₁ = R₂ :=
  CategoryTheory.Functor.ext
    (fun n ↦ le_antisymm (leOfHom (e.hom.app n)) (leOfHom (e.inv.app n)))
    fun _ _ _ ↦ Subsingleton.elim _ _

/-- On any bounded pseudometric space of diameter at most $1$ with continuous `T : Ω → Ω`, the
colimit in `RatesCat` of `pressureOneUnitFunctor hdiam hT` equals the colimit of
`coverEntropyFunctor hT` via `colimitLeftKanIso`. -/
theorem colimit_pressureOneUnitFunctor_eq {Ω : Type*} [PseudoMetricSpace Ω] [BoundedSpace Ω]
    (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) {T : Ω → Ω} (hT : Continuous T) :
    Limits.colimit (pressureOneUnitFunctor hdiam hT) = Limits.colimit (coverEntropyFunctor hT) :=
  ratesCat_eq_of_iso <| colimitLeftKanIso (diamFunctor Ω hdiam)
    (coverEntropyFunctor hT) (pressureOneUnitFunctor hdiam hT)
    (pressureOneLeftExtension hdiam hT).hom

section UniversePolymorphicNetwork

universe u

private def uliftDownFunctor {P : Type} [Preorder P] : ULift.{u} P ⥤ P :=
  Monotone.functor fun _ _ h ↦ h
private def uliftUpFunctor {P : Type} [Preorder P] : P ⥤ ULift.{u} P :=
  Monotone.functor fun _ _ h ↦ h
private def uliftUpPostRightAdjoint {P : Type} [Preorder P] :
    PostRightAdjoint (uliftUpFunctor.{u} (P := P)) :=
  PostRightAdjoint.ofPreorder uliftDownFunctor fun _ ↦ le_rfl
private def uliftDownPostRightAdjoint {P : Type} [Preorder P] :
    PostRightAdjoint (uliftDownFunctor.{u} (P := P)) :=
  PostRightAdjoint.ofPreorder uliftUpFunctor fun _ ↦ le_rfl

private lemma colimit_uliftDownFunctor_comp_eq {P : Type} [Preorder P] (G : P ⥤ EReal) :
    Limits.colimit (uliftDownFunctor.{u} ⋙ G) = Limits.colimit G :=
  (HasPostRightAdjoint.colimit_eq ⟨uliftDownPostRightAdjoint.{u}⟩ G).symm
private lemma colimit_uliftDownFunctor_ratesCat_eq {P : Type} [Preorder P] (G : P ⥤ RatesCat) :
    Limits.colimit (uliftDownFunctor.{u} ⋙ G) = Limits.colimit G :=
  (ratesCat_eq_of_iso (uliftDownPostRightAdjoint.{u}.colimitIso G)).symm

private def uEntropyVertexCat (Ω : Type u) [TopologicalSpace Ω] : Fin 3 → Type u
  | ⟨0, _⟩ => OpenCover Ω | ⟨1, _⟩ => ULift.{u} EpsCat | ⟨_ + 2, _⟩ => ULift.{u} EpsCat

private instance instPreorderUEntropyVertexCat {Ω : Type u} [TopologicalSpace Ω] :
    (v : Fin 3) → Preorder (uEntropyVertexCat Ω v)
  | ⟨0, _⟩ => inferInstanceAs (Preorder (OpenCover Ω))
  | ⟨1, _⟩ => inferInstanceAs (Preorder (ULift.{u} EpsCat))
  | ⟨_ + 2, _⟩ => inferInstanceAs (Preorder (ULift.{u} EpsCat))

private noncomputable def uEntropyVertexFunctor {Ω : Type u} [PseudoMetricSpace Ω] {T : Ω → Ω}
    (hT : Continuous T) {S : Type*} [Category* S] (L : RatesCat ⥤ S) :
    (v : Fin 3) → uEntropyVertexCat Ω v ⥤ S
  | ⟨0, _⟩ => coverEntropyFunctor hT ⋙ L
  | ⟨1, _⟩ => uliftDownFunctor.{u} ⋙ pressureTwoFunctor Ω T ⋙ L
  | ⟨_ + 2, _⟩ => uliftDownFunctor.{u} ⋙ pressureThreeFunctor Ω T ⋙ L

private noncomputable def uEntropyNetworkEdge {Ω : Type u} [MetricSpace Ω] [CompactSpace Ω]
    {T : Ω → Ω} (hT : Continuous T) {S : Type*} [Category* S] (L : RatesCat ⥤ S) {i j : Fin 3}
    (e : @Quiver.Hom (Fin 3) entropyFin3Quiver i j) :
    EntanglementEdge (uEntropyVertexFunctor hT L i) (uEntropyVertexFunctor hT L j) :=
  match e with
  | .zeroToOne =>
    { Param := ULift.{u} ℕ
      leftFunctor := uliftDownFunctor.{u} ⋙ exhaustiveUDC Ω ⋙ expandUDC Ω ⋙ iotaUDC Ω
      postRightAdj :=
        uliftDownPostRightAdjoint.{u}.comp (expandedExhaustiveOpenCoverPostRightAdjoint Ω)
      rightFunctor := uliftDownFunctor.{u} ⋙ (exhaustiveUDC Ω ⋙ expandUDC Ω ⋙ iotaUDC Ω) ⋙
        lebesgueFunctor Ω ⋙ timesEps (49 / 100) (by norm_num) ⋙ uliftUpFunctor.{u}
      entangle := Functor.whiskerLeft
        (uliftDownFunctor.{u} ⋙ exhaustiveUDC Ω ⋙ expandUDC Ω ⋙ iotaUDC Ω)
        (Functor.whiskerRight (etaCoverToTwo hT) L) }
  | .oneToTwo =>
    { Param := ULift.{u} EpsCat, leftFunctor := 𝟭 _, rightFunctor := 𝟭 _
      postRightAdj := PostRightAdjoint.id _
      entangle := Functor.whiskerLeft uliftDownFunctor.{u}
        (Functor.whiskerRight (etaTwoThree Ω T) L) }
  | .twoToZero =>
    { Param := ULift.{u} ℕ, rightFunctor := uliftDownFunctor.{u} ⋙ exhaustiveUDC Ω ⋙ iotaUDC Ω
      leftFunctor := ((uliftDownFunctor.{u} ⋙ exhaustiveUDC Ω ⋙ grainFunctor Ω) ⋙
        timesEps (202 / 100) (by norm_num)) ⋙ uliftUpFunctor.{u}
      postRightAdj := ((uliftDownPostRightAdjoint.{u}.comp (exhaustiveGrainPostRightAdjoint Ω)).comp
        (timesEpsPostRightAdjoint (202 / 100) (by norm_num))).comp uliftUpPostRightAdjoint.{u}
      entangle := Functor.whiskerLeft uliftDownFunctor.{u}
        (Functor.whiskerRight (etaThreeToCoverExhaustive hT) L) }
  | .twoToOne =>
    { Param := ULift.{u} EpsCat, leftFunctor := 𝟭 _,
      postRightAdj := PostRightAdjoint.id _
      rightFunctor := uliftDownFunctor.{u} ⋙ timesEps (1 / 2) (by norm_num) ⋙ uliftUpFunctor.{u}
      entangle := Functor.whiskerLeft uliftDownFunctor.{u}
        (Functor.whiskerRight (etaThreeTwo Ω T) L) }

/-- Categorical colimit equivalence directly in `RatesCat` (`ℕ ⥤ ℝ≥0∞`): on any compact metric
space `Ω` of diameter at most $1$ with continuous `T : Ω → Ω`, the `RatesCat` colimits of
`pressureTwoFunctor Ω T`, `pressureThreeFunctor Ω T`, `pressureOneUnitFunctor hdiam hT`, and
`coverEntropyFunctor hT` all coincide. -/
theorem colimit_ratesCat_pressure_eq {Ω : Type u} [MetricSpace Ω] [CompactSpace Ω]
    (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) {T : Ω → Ω} (hT : Continuous T) :
    Limits.colimit (pressureTwoFunctor Ω T) = Limits.colimit (pressureThreeFunctor Ω T) ∧
      Limits.colimit (pressureTwoFunctor Ω T) = Limits.colimit (coverEntropyFunctor hT) ∧
      Limits.colimit (pressureOneUnitFunctor hdiam hT) =
        Limits.colimit (coverEntropyFunctor hT) := by
  have hcol (j : Fin 3) : Limits.colimit (uEntropyVertexFunctor hT (𝟭 RatesCat) 0) =
      Limits.colimit (uEntropyVertexFunctor hT (𝟭 RatesCat) j) :=
    let ⟨p₁⟩ := nonempty_path_entropyFin3Quiver 0 j
    let ⟨p₂⟩ := nonempty_path_entropyFin3Quiver j 0
    ratesCat_eq_of_iso (@colimitIsoOfMutualPaths (Fin 3) entropyFin3Quiver
      RatesCat _ _ (uEntropyVertexCat Ω) _ _ (uEntropyVertexFunctor hT (𝟭 RatesCat))
      (uEntropyNetworkEdge hT (𝟭 RatesCat)) 0 j p₁ p₂)
  have h01 := hcol 1; have h02 := hcol 2
  change Limits.colimit (coverEntropyFunctor hT ⋙ 𝟭 RatesCat) =
    Limits.colimit (uliftDownFunctor.{u} ⋙ pressureTwoFunctor Ω T ⋙ 𝟭 RatesCat) at h01
  change Limits.colimit (coverEntropyFunctor hT ⋙ 𝟭 RatesCat) =
    Limits.colimit (uliftDownFunctor.{u} ⋙ pressureThreeFunctor Ω T ⋙ 𝟭 RatesCat) at h02
  rw [Functor.comp_id, Functor.comp_id, colimit_uliftDownFunctor_ratesCat_eq] at h01 h02
  exact ⟨h01.symm.trans h02, h01.symm, colimit_pressureOneUnitFunctor_eq hdiam hT⟩

/-- For any compact metric space `Ω`, continuous `T : Ω → Ω`, and rate-extraction functor
`L : RatesCat ⥤ EReal`, the categorical colimits of `coverEntropyFunctor hT ⋙ L` and
`pressureTwoFunctor Ω T ⋙ L` coincide via `entanglement_colimit_eq_of_stronglyConnected_fin`. -/
theorem colimit_coverEntropyFunctor_eq_colimit_pressureTwoFunctor {Ω : Type u} [MetricSpace Ω]
    [CompactSpace Ω] {T : Ω → Ω} (hT : Continuous T) (L : RatesCat ⥤ EReal) :
    Limits.colimit (coverEntropyFunctor hT ⋙ L) = Limits.colimit (pressureTwoFunctor Ω T ⋙ L) := by
  have heq :=
    @entanglement_colimit_eq_of_stronglyConnected_fin 3 entropyFin3Quiver EReal _ _
      (uEntropyVertexCat Ω) _ (uEntropyVertexFunctor hT L) (uEntropyNetworkEdge hT L)
      nonempty_path_entropyFin3Quiver 0 1
  change Limits.colimit (coverEntropyFunctor hT ⋙ L) =
    Limits.colimit (uliftDownFunctor.{u} ⋙ pressureTwoFunctor Ω T ⋙ L) at heq
  rwa [colimit_uliftDownFunctor_comp_eq] at heq

/-- For any compact metric space `Ω`, continuous `T : Ω → Ω`, and rate-extraction functor
`L : RatesCat ⥤ EReal`, the categorical colimits of `coverEntropyFunctor hT ⋙ L` and
`pressureThreeFunctor Ω T ⋙ L` coincide via `entanglement_colimit_eq_of_stronglyConnected_fin`. -/
theorem colimit_coverEntropyFunctor_eq_colimit_pressureThreeFunctor {Ω : Type u} [MetricSpace Ω]
    [CompactSpace Ω] {T : Ω → Ω} (hT : Continuous T) (L : RatesCat ⥤ EReal) :
    Limits.colimit (coverEntropyFunctor hT ⋙ L) =
      Limits.colimit (pressureThreeFunctor Ω T ⋙ L) := by
  have heq :=
    @entanglement_colimit_eq_of_stronglyConnected_fin 3 entropyFin3Quiver EReal _ _
      (uEntropyVertexCat Ω) _ (uEntropyVertexFunctor hT L) (uEntropyNetworkEdge hT L)
      nonempty_path_entropyFin3Quiver 0 2
  change Limits.colimit (coverEntropyFunctor hT ⋙ L) =
    Limits.colimit (uliftDownFunctor.{u} ⋙ pressureThreeFunctor Ω T ⋙ L) at heq
  rwa [colimit_uliftDownFunctor_comp_eq] at heq

/-- For any compact metric space `Ω`, continuous `T : Ω → Ω`, and rate-extraction functor
`L : RatesCat ⥤ EReal`, the categorical colimits of `pressureTwoFunctor Ω T ⋙ L` and
`pressureThreeFunctor Ω T ⋙ L` coincide. -/
theorem colimit_pressureTwoFunctor_eq_colimit_pressureThreeFunctor {Ω : Type u} [MetricSpace Ω]
    [CompactSpace Ω] {T : Ω → Ω} (hT : Continuous T) (L : RatesCat ⥤ EReal) :
    Limits.colimit (pressureTwoFunctor Ω T ⋙ L) =
      Limits.colimit (pressureThreeFunctor Ω T ⋙ L) :=
  (colimit_coverEntropyFunctor_eq_colimit_pressureTwoFunctor hT L).symm.trans
    (colimit_coverEntropyFunctor_eq_colimit_pressureThreeFunctor hT L)

/-- Sixfold colimit equality on any compact metric space `Ω` with continuous `T : Ω → Ω`:
all upper (`logLimSupFunctor`) and lower (`logLimInfFunctor`) categorical colimits of open-cover,
metric-spanning, and metric-separation complexity functors are equal. -/
theorem colimit_sixfold_entropy_eq {Ω : Type u} [MetricSpace Ω] [CompactSpace Ω] {T : Ω → Ω}
    (hT : Continuous T) :
    Limits.colimit (coverEntropyFunctor hT ⋙ logLimInfFunctor) =
        Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) ∧
      Limits.colimit (pressureTwoFunctor Ω T ⋙ logLimSupFunctor) =
        Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) ∧
      Limits.colimit (pressureTwoFunctor Ω T ⋙ logLimInfFunctor) =
        Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) ∧
      Limits.colimit (pressureThreeFunctor Ω T ⋙ logLimSupFunctor) =
        Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) ∧
      Limits.colimit (pressureThreeFunctor Ω T ⋙ logLimInfFunctor) =
        Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) := by
  have hcov_inf : Limits.colimit (coverEntropyFunctor hT ⋙ logLimInfFunctor) =
      Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) := by
    rw [coverEntropyFunctor_comp_logLimInfFunctor_eq hT]
  exact ⟨hcov_inf, (colimit_coverEntropyFunctor_eq_colimit_pressureTwoFunctor hT _).symm,
    (colimit_coverEntropyFunctor_eq_colimit_pressureTwoFunctor hT _).symm.trans hcov_inf,
    (colimit_coverEntropyFunctor_eq_colimit_pressureThreeFunctor hT _).symm,
    (colimit_coverEntropyFunctor_eq_colimit_pressureThreeFunctor hT _).symm.trans hcov_inf⟩

end UniversePolymorphicNetwork
end EntanglementNetwork

end Papers.arxiv_2301_09205
