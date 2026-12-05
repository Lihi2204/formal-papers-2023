module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojiang Li, Wen Chen, Zhendong Li, Qingqing
   Wu, Nan Cheng, Changle Li, Linglong Dai, "Robust Weighted Sum-Rate Maximization for
   Transmissive RIS Transmitter Enabled RSMA Networks", arXiv:2307.12307 (v1),
   https://arxiv.org/abs/2307.12307v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_12307/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Transmissive RIS-Enabled RSMA Downlink System Model

Formalization of the downlink multi-user 1-layer rate-splitting multiple access (RSMA) system model
with a transmissive reconfigurable intelligent surface (RIS) transmitter from `arXiv:2307.12307v1`
(Section II.A, Eqs. (1)–(4), and total/interference power identities in Eqs. (11a)–(11c)):

- **Transmissive RIS precoder (`RISPrecoder`, `RISPrecoder.IsUnitModulus`)**: common/private
  precoders `(f_c, f_1, ..., f_K)` in `EuclideanSpace ℂ (Fin N)` with elementwise unit-modulus
  bounds `|f_{c,n}| ≤ 1`, `|f_{k,n}| ≤ 1`, norm-squared bounds `‖f_c‖^2 ≤ N`, `‖f_k‖^2 ≤ N`,
  product equivalence `RISPrecoder.equivPi`, homeomorphism `RISPrecoder.homeomorphPi`, and
  compactness `isCompact_unitModulusSet`.
- **Transmit power and common rate allocations (`PowerAllocation`, `CommonRateAllocation`)**:
  power vector `(p_c, p_1, ..., p_K)` with budget constraint `PowerAllocation.IsFeasible`,
  bounds (`PowerAllocation.common_le`, `PowerAllocation.priv_le`), compactness
  `isCompact_powerFeasibleSet`, and common rate allocation `(C_1, ..., C_K)` with `total` and
  `IsNonneg`.
- **Baseband signal model, SINRs, and achievable rates**: `ChannelEnsemble`, `transmittedSignal`
  (Eq. (2)), `receivedSignal` (Eq. (1)), `receivedSignal_eq`, powers (`commonSignalPower`,
  `privateSignalPower`, `interfCommonPower`, `interfPrivatePower`, `totalCommonPower`,
  `totalPrivatePower`), Eqs. (11b)–(11c), SINRs (`commonSINR`, `privateSINR`, Eqs. (4a)–(4b)),
  rates (`commonRate`, `privateRate`, `userSumRate`, `weightedSumRate`, Eq. (3)), upper bounds,
  and continuity (`continuous_commonRate`, `continuous_privateRate`).

## Main declarations

- `RISPrecoder`, `RISPrecoder.IsUnitModulus`, `RISPrecoder.isUnitModulus_def`,
  `RISPrecoder.isUnitModulus_iff`, `RISPrecoder.norm_common_sq_le`,
  `RISPrecoder.norm_priv_sq_le`, `RISPrecoder.equivPi`, `RISPrecoder.homeomorphPi`,
  `RISPrecoder.continuous_common`, `RISPrecoder.continuous_priv`, `isCompact_unitModulusSet`.
- `PowerAllocation`, `PowerAllocation.IsFeasible`, `PowerAllocation.isFeasible_def`,
  `PowerAllocation.isFeasible_iff`, `PowerAllocation.common_le`, `PowerAllocation.priv_le`,
  `PowerAllocation.equivProd`, `PowerAllocation.homeomorphProd`,
  `PowerAllocation.continuous_common`, `PowerAllocation.continuous_priv`,
  `isCompact_powerFeasibleSet`.
- `CommonRateAllocation`, `CommonRateAllocation.total`, `CommonRateAllocation.total_def`,
  `CommonRateAllocation.IsNonneg`, `CommonRateAllocation.isNonneg_def`,
  `CommonRateAllocation.isNonneg_iff`, `CommonRateAllocation.equivFun`,
  `CommonRateAllocation.homeomorphFun`, `CommonRateAllocation.continuous_rate`,
  `CommonRateAllocation.continuous_total`.
- `ChannelEnsemble`, `transmittedSignal`, `transmittedSignal_def`, `receivedSignal`,
  `receivedSignal_def`, `receivedSignal_eq`.
- `commonSignalPower`, `privateSignalPower`, `interfCommonPower`, `interfPrivatePower`,
  `totalCommonPower`, `totalPrivatePower`, `totalPrivatePower_eq_totalCommonPower_sub`,
  `interfPrivatePower_eq_totalPrivatePower_sub`, `interfCommonPower_pos`, `interfPrivatePower_pos`,
  `totalCommonPower_pos`, `totalPrivatePower_pos`.
- `commonSINR`, `privateSINR`, `commonRate`, `privateRate`, `userSumRate`, `weightedSumRate`,
  `commonSINR_nonneg`, `privateSINR_nonneg`, `commonRate_nonneg`, `privateRate_nonneg`,
  `commonRate_eq_logb_total_div_interf`, `privateRate_eq_logb_total_div_interf`,
  `commonSINR_le_bound`, `privateSINR_le_bound`, `commonRate_le_logb_bound`,
  `privateRate_le_logb_bound`, `commonRate_le_linear_bound`, `privateRate_le_linear_bound`,
  `continuous_commonRate`, `continuous_privateRate`.

## Source correspondence

- `arXiv:2307.12307v1`, Section II.A, Eq. (1): `receivedSignal`, `receivedSignal_eq`.
- `arXiv:2307.12307v1`, Section II.A, Eq. (2): `transmittedSignal`.
- `arXiv:2307.12307v1`, Section II.A, Eq. (3): `commonRate`, `privateRate`, `userSumRate`.
- `arXiv:2307.12307v1`, Section II.A, Eqs. (4a)–(4b): `commonSINR`, `privateSINR`.
- `arXiv:2307.12307v1`, Section II.B, Eqs. (7a), (7d)–(7f): `weightedSumRate`,
  `CommonRateAllocation.IsNonneg`, `PowerAllocation.IsFeasible`, `RISPrecoder.IsUnitModulus`.
- `arXiv:2307.12307v1`, Section III.B, Eqs. (11a)–(11c): `totalCommonPower`, `totalPrivatePower`,
  `interfCommonPower`, `interfPrivatePower`, `totalPrivatePower_eq_totalCommonPower_sub`,
  `interfPrivatePower_eq_totalPrivatePower_sub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_12307

noncomputable section

open scoped InnerProductSpace

/-! ### Decision Variable Spaces -/

/-- Transmissive RIS precoding matrix `F = [f_c, f_1, ..., f_K] ∈ ℂ^{N × (K + 1)}`, storing the
common-stream precoding vector `common` (`f_c`) and private-stream precoding vectors `priv k`
(`f_k`) in `EuclideanSpace ℂ (Fin N)`. -/
@[ext]
structure RISPrecoder (N K : ℕ) where
  /-- Common-stream RIS transmissive coefficient vector `f_c ∈ ℂ^N`. -/
  common : EuclideanSpace ℂ (Fin N)
  /-- Private-stream RIS transmissive coefficient vectors `f_k ∈ ℂ^N` for `k ∈ Fin K`. -/
  priv : Fin K → EuclideanSpace ℂ (Fin N)

/-- Elementwise transmissive amplitude constraint `|f_{c,n}| ≤ 1` and `|f_{k,n}| ≤ 1` (Eq. (7f)). -/
def RISPrecoder.IsUnitModulus {N K : ℕ} (F : RISPrecoder N K) : Prop :=
  (∀ n, ‖F.common n‖ ≤ 1) ∧ (∀ k n, ‖F.priv k n‖ ≤ 1)

/-- Definitional equality for `RISPrecoder.IsUnitModulus`. -/
theorem RISPrecoder.isUnitModulus_def {N K : ℕ} (F : RISPrecoder N K) :
    F.IsUnitModulus = ((∀ n, ‖F.common n‖ ≤ 1) ∧ (∀ k n, ‖F.priv k n‖ ≤ 1)) := rfl

/-- Logical equivalence unfolding `RISPrecoder.IsUnitModulus`. -/
@[simp]
theorem RISPrecoder.isUnitModulus_iff {N K : ℕ} (F : RISPrecoder N K) :
    F.IsUnitModulus ↔ (∀ n, ‖F.common n‖ ≤ 1) ∧ (∀ k n, ‖F.priv k n‖ ≤ 1) := Iff.rfl

private lemma euclideanSpace_norm_sq_le_of_coord_le_one {N : ℕ}
    (v : EuclideanSpace ℂ (Fin N)) (hv : ∀ n, ‖v n‖ ≤ 1) : ‖v‖ ^ 2 ≤ N := by
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ n : Fin N, ‖v n‖ ^ 2
      ≤ ∑ _n : Fin N, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun n _ =>
        sq_le_sq' (by linarith [norm_nonneg (v n)]) (hv n)
    _ = N := by simp

/-- Under elementwise unit-modulus constraints, `‖F.common‖^2 ≤ N`. -/
theorem RISPrecoder.norm_common_sq_le {N K : ℕ} {F : RISPrecoder N K}
    (hF : F.IsUnitModulus) : ‖F.common‖ ^ 2 ≤ N :=
  euclideanSpace_norm_sq_le_of_coord_le_one F.common hF.1

/-- Under elementwise unit-modulus constraints, `‖F.priv k‖^2 ≤ N` for every user `k`. -/
theorem RISPrecoder.norm_priv_sq_le {N K : ℕ} {F : RISPrecoder N K}
    (hF : F.IsUnitModulus) (k : Fin K) : ‖F.priv k‖ ^ 2 ≤ N :=
  euclideanSpace_norm_sq_le_of_coord_le_one (F.priv k) (hF.2 k)

/-- Coordinate equivalence between `RISPrecoder N K` and `(Fin N → ℂ) × (Fin K → Fin N → ℂ)`. -/
def RISPrecoder.equivPi (N K : ℕ) :
    RISPrecoder N K ≃ (Fin N → ℂ) × (Fin K → Fin N → ℂ) where
  toFun F :=
    (EuclideanSpace.equiv (Fin N) ℂ F.common,
      fun k => EuclideanSpace.equiv (Fin N) ℂ (F.priv k))
  invFun x :=
    ⟨(EuclideanSpace.equiv (Fin N) ℂ).symm x.1,
      fun k => (EuclideanSpace.equiv (Fin N) ℂ).symm (x.2 k)⟩
  left_inv F := by ext <;> simp
  right_inv x := by ext <;> simp

@[simp]
theorem RISPrecoder.equivPi_apply (N K : ℕ) (F : RISPrecoder N K) :
    RISPrecoder.equivPi N K F =
      (EuclideanSpace.equiv (Fin N) ℂ F.common,
        fun k => EuclideanSpace.equiv (Fin N) ℂ (F.priv k)) := rfl

@[simp]
theorem RISPrecoder.equivPi_symm_apply (N K : ℕ)
    (x : (Fin N → ℂ) × (Fin K → Fin N → ℂ)) :
    (RISPrecoder.equivPi N K).symm x =
      ⟨(EuclideanSpace.equiv (Fin N) ℂ).symm x.1,
        fun k => (EuclideanSpace.equiv (Fin N) ℂ).symm (x.2 k)⟩ := rfl

/-- Product topology on `RISPrecoder N K` induced by `RISPrecoder.equivPi N K`. -/
instance instTopologicalSpaceRISPrecoder (N K : ℕ) : TopologicalSpace (RISPrecoder N K) :=
  TopologicalSpace.induced (RISPrecoder.equivPi N K) inferInstance

/-- Homeomorphism between `RISPrecoder N K` and `(Fin N → ℂ) × (Fin K → Fin N → ℂ)`. -/
def RISPrecoder.homeomorphPi (N K : ℕ) :
    RISPrecoder N K ≃ₜ (Fin N → ℂ) × (Fin K → Fin N → ℂ) where
  toEquiv := RISPrecoder.equivPi N K
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp]
theorem RISPrecoder.coe_homeomorphPi (N K : ℕ) :
    (RISPrecoder.homeomorphPi N K :
      RISPrecoder N K → (Fin N → ℂ) × (Fin K → Fin N → ℂ)) =
      RISPrecoder.equivPi N K := rfl

/-- The common-stream precoder projection `F ↦ F.common` is continuous. -/
@[continuity, fun_prop]
theorem RISPrecoder.continuous_common {N K : ℕ} :
    Continuous (fun F : RISPrecoder N K => F.common) :=
  (EuclideanSpace.equiv (Fin N) ℂ).symm.continuous.comp
    (continuous_fst.comp (RISPrecoder.homeomorphPi N K).continuous)

/-- Each private-stream precoder projection `F ↦ F.priv k` is continuous. -/
@[continuity, fun_prop]
theorem RISPrecoder.continuous_priv {N K : ℕ} (k : Fin K) :
    Continuous (fun F : RISPrecoder N K => F.priv k) :=
  (EuclideanSpace.equiv (Fin N) ℂ).symm.continuous.comp
    ((continuous_apply k).comp (continuous_snd.comp (RISPrecoder.homeomorphPi N K).continuous))

/-- The set of unit-modulus transmissive RIS precoders `{F : RISPrecoder N K | F.IsUnitModulus}`
is compact. -/
theorem isCompact_unitModulusSet (N K : ℕ) :
    IsCompact {F : RISPrecoder N K | F.IsUnitModulus} := by
  let B : Set (Fin N → ℂ) := Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
  let S : Set ((Fin N → ℂ) × (Fin K → Fin N → ℂ)) := B ×ˢ Set.univ.pi fun _ => B
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hS : IsCompact S := hB.prod (isCompact_univ_pi fun _ => hB)
  have hpre : {F : RISPrecoder N K | F.IsUnitModulus} =
      (RISPrecoder.homeomorphPi N K) ⁻¹' S := by
    ext F
    simp [B, S]
  rw [hpre]
  exact (RISPrecoder.homeomorphPi N K).isCompact_preimage.mpr hS

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Transmit power allocation `p = [p_c, p_1, ..., p_K]^T ∈ ℝ^{K + 1}` across the common stream
and the `K` private streams. -/
@[ext]
structure PowerAllocation (K : ℕ) where
  /-- Transmit power `p_c` allocated to the common stream. -/
  common : ℝ
  /-- Transmit power `p_k` allocated to the `k`-th private stream. -/
  priv : Fin K → ℝ

/-- Feasibility of a power allocation `p` under nonnegativity and total transmit power budget
`P_t`: `p_c ≥ 0`, `p_k ≥ 0` for all `k`, and `p_c + ∑ k, p_k ≤ P_t` (Eq. (7e)). -/
def PowerAllocation.IsFeasible {K : ℕ} (P_t : ℝ) (p : PowerAllocation K) : Prop :=
  0 ≤ p.common ∧ (∀ k, 0 ≤ p.priv k) ∧ p.common + ∑ k : Fin K, p.priv k ≤ P_t

/-- Definitional equality for `PowerAllocation.IsFeasible`. -/
theorem PowerAllocation.isFeasible_def {K : ℕ} (P_t : ℝ) (p : PowerAllocation K) :
    p.IsFeasible P_t =
      (0 ≤ p.common ∧ (∀ k, 0 ≤ p.priv k) ∧ p.common + ∑ k : Fin K, p.priv k ≤ P_t) := rfl

/-- Logical equivalence unfolding `PowerAllocation.IsFeasible`. -/
@[simp]
theorem PowerAllocation.isFeasible_iff {K : ℕ} (P_t : ℝ) (p : PowerAllocation K) :
    p.IsFeasible P_t ↔
      0 ≤ p.common ∧ (∀ k, 0 ≤ p.priv k) ∧ p.common + ∑ k : Fin K, p.priv k ≤ P_t := Iff.rfl

/-- Any feasible power allocation satisfies `p.common ≤ P_t`. -/
theorem PowerAllocation.common_le {K : ℕ} {P_t : ℝ} {p : PowerAllocation K}
    (hp : p.IsFeasible P_t) : p.common ≤ P_t := by
  have hsum : 0 ≤ ∑ k : Fin K, p.priv k := Finset.sum_nonneg fun k _ => hp.2.1 k
  linarith [hp.2.2]

/-- Any feasible power allocation satisfies `p.priv k ≤ P_t` for every user `k`. -/
theorem PowerAllocation.priv_le {K : ℕ} {P_t : ℝ} {p : PowerAllocation K}
    (hp : p.IsFeasible P_t) (k : Fin K) : p.priv k ≤ P_t := by
  have hk : p.priv k ≤ ∑ j : Fin K, p.priv j :=
    Finset.single_le_sum (fun j _ => hp.2.1 j) (Finset.mem_univ k)
  linarith [hp.1, hp.2.2]

/-- Coordinate equivalence between `PowerAllocation K` and `ℝ × (Fin K → ℝ)`. -/
def PowerAllocation.equivProd (K : ℕ) : PowerAllocation K ≃ ℝ × (Fin K → ℝ) where
  toFun p := (p.common, p.priv)
  invFun x := ⟨x.1, x.2⟩
  left_inv p := by ext <;> rfl
  right_inv x := by ext <;> rfl

@[simp]
theorem PowerAllocation.equivProd_apply (K : ℕ) (p : PowerAllocation K) :
    PowerAllocation.equivProd K p = (p.common, p.priv) := rfl

@[simp]
theorem PowerAllocation.equivProd_symm_apply (K : ℕ) (x : ℝ × (Fin K → ℝ)) :
    (PowerAllocation.equivProd K).symm x = ⟨x.1, x.2⟩ := rfl

/-- Product topology on `PowerAllocation K` induced by `PowerAllocation.equivProd K`. -/
instance instTopologicalSpacePowerAllocation (K : ℕ) : TopologicalSpace (PowerAllocation K) :=
  TopologicalSpace.induced (PowerAllocation.equivProd K) inferInstance

/-- Homeomorphism between `PowerAllocation K` and `ℝ × (Fin K → ℝ)`. -/
def PowerAllocation.homeomorphProd (K : ℕ) : PowerAllocation K ≃ₜ ℝ × (Fin K → ℝ) where
  toEquiv := PowerAllocation.equivProd K
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp]
theorem PowerAllocation.coe_homeomorphProd (K : ℕ) :
    (PowerAllocation.homeomorphProd K : PowerAllocation K → ℝ × (Fin K → ℝ)) =
      PowerAllocation.equivProd K := rfl

/-- The common-stream power projection `p ↦ p.common` is continuous. -/
@[continuity, fun_prop]
theorem PowerAllocation.continuous_common {K : ℕ} :
    Continuous (fun p : PowerAllocation K => p.common) :=
  continuous_fst.comp (PowerAllocation.homeomorphProd K).continuous

/-- Each private-stream power projection `p ↦ p.priv k` is continuous. -/
@[continuity, fun_prop]
theorem PowerAllocation.continuous_priv {K : ℕ} (k : Fin K) :
    Continuous (fun p : PowerAllocation K => p.priv k) :=
  (continuous_apply k).comp (continuous_snd.comp (PowerAllocation.homeomorphProd K).continuous)

/-- The feasible power allocation simplex `{p : PowerAllocation K | p.IsFeasible P_t}` is
compact for every `P_t : ℝ`. -/
theorem isCompact_powerFeasibleSet {K : ℕ} (P_t : ℝ) :
    IsCompact {p : PowerAllocation K | p.IsFeasible P_t} := by
  let B : Set (ℝ × (Fin K → ℝ)) :=
    Set.Icc (0 : ℝ) P_t ×ˢ Set.univ.pi fun _ => Set.Icc (0 : ℝ) P_t
  let Kset : Set (PowerAllocation K) := (PowerAllocation.homeomorphProd K) ⁻¹' B
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hK : IsCompact Kset := (PowerAllocation.homeomorphProd K).isCompact_preimage.mpr hB
  have hsub : {p : PowerAllocation K | p.IsFeasible P_t} ⊆ Kset := by
    intro p hp
    simp only [Kset, Set.mem_preimage, PowerAllocation.coe_homeomorphProd,
      PowerAllocation.equivProd_apply, B, Set.mem_prod, Set.mem_Icc, Set.mem_pi,
      Set.mem_univ, forall_true_left]
    exact ⟨⟨hp.1, PowerAllocation.common_le hp⟩, fun k => ⟨hp.2.1 k, PowerAllocation.priv_le hp k⟩⟩
  have hclosed : IsClosed {p : PowerAllocation K | p.IsFeasible P_t} := by
    have hset : {p : PowerAllocation K | p.IsFeasible P_t} =
        {p | 0 ≤ p.common} ∩ (⋂ k, {p | 0 ≤ p.priv k}) ∩
          {p | p.common + ∑ k : Fin K, p.priv k ≤ P_t} := by
      ext p
      simp only [PowerAllocation.isFeasible_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
      tauto
    rw [hset]
    refine ((isClosed_le continuous_const PowerAllocation.continuous_common).inter
      (isClosed_iInter fun k =>
        isClosed_le continuous_const (PowerAllocation.continuous_priv k))).inter ?_
    exact isClosed_le
      (PowerAllocation.continuous_common.add
        (continuous_finset_sum' Finset.univ (fun k (p : PowerAllocation K) => p.priv k)
          fun k _ => PowerAllocation.continuous_priv k))
      continuous_const
  exact hK.of_isClosed_subset hclosed hsub

/-- Common rate allocation `c = [C_1, ..., C_K]^T ∈ ℝ^K` splitting the common stream rate across
the `K` users. -/
@[ext]
structure CommonRateAllocation (K : ℕ) where
  /-- Common rate portion `C_k` allocated to user `k`. -/
  rate : Fin K → ℝ

/-- Total allocated common rate `∑ k, C_k` across all users. -/
def CommonRateAllocation.total {K : ℕ} (c : CommonRateAllocation K) : ℝ :=
  ∑ k : Fin K, c.rate k

/-- Definitional equality for `CommonRateAllocation.total`. -/
@[simp]
theorem CommonRateAllocation.total_def {K : ℕ} (c : CommonRateAllocation K) :
    c.total = ∑ k : Fin K, c.rate k := rfl

/-- Nonnegativity constraint `C_k ≥ 0` for all users `k` (Eq. (7d)). -/
def CommonRateAllocation.IsNonneg {K : ℕ} (c : CommonRateAllocation K) : Prop :=
  ∀ k, 0 ≤ c.rate k

/-- Definitional equality for `CommonRateAllocation.IsNonneg`. -/
theorem CommonRateAllocation.isNonneg_def {K : ℕ} (c : CommonRateAllocation K) :
    c.IsNonneg = (∀ k, 0 ≤ c.rate k) := rfl

/-- Logical equivalence unfolding `CommonRateAllocation.IsNonneg`. -/
@[simp]
theorem CommonRateAllocation.isNonneg_iff {K : ℕ} (c : CommonRateAllocation K) :
    c.IsNonneg ↔ ∀ k, 0 ≤ c.rate k := Iff.rfl

/-- Coordinate equivalence between `CommonRateAllocation K` and `Fin K → ℝ`. -/
def CommonRateAllocation.equivFun (K : ℕ) : CommonRateAllocation K ≃ (Fin K → ℝ) where
  toFun c := c.rate
  invFun r := ⟨r⟩
  left_inv c := by ext; rfl
  right_inv r := rfl

@[simp]
theorem CommonRateAllocation.equivFun_apply (K : ℕ) (c : CommonRateAllocation K) :
    CommonRateAllocation.equivFun K c = c.rate := rfl

@[simp]
theorem CommonRateAllocation.equivFun_symm_apply (K : ℕ) (r : Fin K → ℝ) :
    (CommonRateAllocation.equivFun K).symm r = ⟨r⟩ := rfl

/-- Product topology on `CommonRateAllocation K` induced by `CommonRateAllocation.equivFun K`. -/
instance instTopologicalSpaceCommonRateAllocation (K : ℕ) :
    TopologicalSpace (CommonRateAllocation K) :=
  TopologicalSpace.induced (CommonRateAllocation.equivFun K) inferInstance

/-- Homeomorphism between `CommonRateAllocation K` and `Fin K → ℝ`. -/
def CommonRateAllocation.homeomorphFun (K : ℕ) : CommonRateAllocation K ≃ₜ (Fin K → ℝ) where
  toEquiv := CommonRateAllocation.equivFun K
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp]
theorem CommonRateAllocation.coe_homeomorphFun (K : ℕ) :
    (CommonRateAllocation.homeomorphFun K : CommonRateAllocation K → Fin K → ℝ) =
      CommonRateAllocation.equivFun K := rfl

/-- Each user's common-rate projection `c ↦ c.rate k` is continuous. -/
@[continuity, fun_prop]
theorem CommonRateAllocation.continuous_rate {K : ℕ} (k : Fin K) :
    Continuous (fun c : CommonRateAllocation K => c.rate k) :=
  (continuous_apply k).comp (CommonRateAllocation.homeomorphFun K).continuous

/-- The total common rate `c ↦ c.total` is continuous. -/
@[continuity, fun_prop]
theorem CommonRateAllocation.continuous_total {K : ℕ} :
    Continuous (fun c : CommonRateAllocation K => c.total) := by
  simp only [CommonRateAllocation.total_def]
  exact continuous_finset_sum' Finset.univ (fun k (c : CommonRateAllocation K) => c.rate k)
    fun k _ => CommonRateAllocation.continuous_rate k

/-! ### Baseband Signal Model (Section II.A, Eqs. (1)–(2)) -/

/-- Downlink channel ensemble `(h_1, ..., h_K)` where `h_k ∈ ℂ^N` is the channel vector between
the `N` transmissive RIS sub-arrays and user `k`. -/
abbrev ChannelEnsemble (N K : ℕ) := Fin K → EuclideanSpace ℂ (Fin N)

/-- Transmitted signal vector `x = f_c √p_c s_c + ∑_{j=1}^K f_j √p_j s_j ∈ ℂ^N` (Eq. (2)). -/
def transmittedSignal {N K : ℕ} (p : PowerAllocation K) (F : RISPrecoder N K)
    (s_c : ℂ) (s : Fin K → ℂ) : EuclideanSpace ℂ (Fin N) :=
  ((Real.sqrt p.common : ℂ) * s_c) • F.common +
    ∑ j : Fin K, ((Real.sqrt (p.priv j) : ℂ) * s j) • F.priv j

/-- Definitional equality for `transmittedSignal`. -/
theorem transmittedSignal_def {N K : ℕ} (p : PowerAllocation K) (F : RISPrecoder N K)
    (s_c : ℂ) (s : Fin K → ℂ) :
    transmittedSignal p F s_c s = ((Real.sqrt p.common : ℂ) * s_c) • F.common +
      ∑ j : Fin K, ((Real.sqrt (p.priv j) : ℂ) * s j) • F.priv j := rfl

/-- Signal received at user `k`: `y_k = h_k^H x + n_k` (Eq. (1)). -/
def receivedSignal {N K : ℕ} (h : ChannelEnsemble N K) (p : PowerAllocation K)
    (F : RISPrecoder N K) (s_c : ℂ) (s : Fin K → ℂ) (n_k : ℂ) (k : Fin K) : ℂ :=
  ⟪h k, transmittedSignal p F s_c s⟫_ℂ + n_k

/-- Definitional equality for `receivedSignal`. -/
theorem receivedSignal_def {N K : ℕ} (h : ChannelEnsemble N K) (p : PowerAllocation K)
    (F : RISPrecoder N K) (s_c : ℂ) (s : Fin K → ℂ) (n_k : ℂ) (k : Fin K) :
    receivedSignal h p F s_c s n_k k = ⟪h k, transmittedSignal p F s_c s⟫_ℂ + n_k := rfl

/-- Explicit inner-product expansion of the received signal `y_k` across the common stream and
all `K` private streams (combining Eqs. (1) and (2)). -/
theorem receivedSignal_eq {N K : ℕ} (h : ChannelEnsemble N K) (p : PowerAllocation K)
    (F : RISPrecoder N K) (s_c : ℂ) (s : Fin K → ℂ) (n_k : ℂ) (k : Fin K) :
    receivedSignal h p F s_c s n_k k =
      (Real.sqrt p.common : ℂ) * s_c * ⟪h k, F.common⟫_ℂ +
        (∑ j : Fin K, (Real.sqrt (p.priv j) : ℂ) * s j * ⟪h k, F.priv j⟫_ℂ) + n_k := by
  rw [receivedSignal_def, transmittedSignal_def, inner_add_right, inner_sum, inner_smul_right]
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun j _ => inner_smul_right _ _ _

/-! ### Signal, Interference, and Total Powers (Eqs. (4a)–(4b), (11a)–(11c)) -/

/-- Desired common-stream received signal power `p_c |h_k^H f_c|^2` at user `k`. -/
def commonSignalPower {N K : ℕ} (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) : ℝ :=
  p.common * Complex.normSq ⟪h_k, F.common⟫_ℂ

/-- Definitional equality for `commonSignalPower`. -/
theorem commonSignalPower_def {N K : ℕ} (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) :
    commonSignalPower h_k p F = p.common * Complex.normSq ⟪h_k, F.common⟫_ℂ := rfl

/-- Desired private-stream received signal power `p_k |h_k^H f_k|^2` at user `k`. -/
def privateSignalPower {N K : ℕ} (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) : ℝ :=
  p.priv k * Complex.normSq ⟪h_k, F.priv k⟫_ℂ

/-- Definitional equality for `privateSignalPower`. -/
theorem privateSignalPower_def {N K : ℕ} (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    privateSignalPower h_k p F k = p.priv k * Complex.normSq ⟪h_k, F.priv k⟫_ℂ := rfl

/-- Interference-plus-noise power `I_{c,k} = ∑_{j ∈ K} p_j |h_k^H f_j|^2 + σ^2` when decoding
the common stream at user `k` (Eq. (4a) denominator / Eq. (11b)). -/
def interfCommonPower {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) : ℝ :=
  (∑ j : Fin K, p.priv j * Complex.normSq ⟪h_k, F.priv j⟫_ℂ) + σ2

/-- Definitional equality for `interfCommonPower`. -/
theorem interfCommonPower_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) :
    interfCommonPower σ2 h_k p F =
      (∑ j : Fin K, p.priv j * Complex.normSq ⟪h_k, F.priv j⟫_ℂ) + σ2 := rfl

/-- Interference-plus-noise power `I_{p,k} = ∑_{j ≠ k} p_j |h_k^H f_j|^2 + σ^2` when decoding
the private stream at user `k` after SIC (Eq. (4b) denominator / Eq. (11c)). -/
def interfPrivatePower {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) : ℝ :=
  (∑ j ∈ Finset.univ.erase k, p.priv j * Complex.normSq ⟪h_k, F.priv j⟫_ℂ) + σ2

/-- Definitional equality for `interfPrivatePower`. -/
theorem interfPrivatePower_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    interfPrivatePower σ2 h_k p F k =
      (∑ j ∈ Finset.univ.erase k, p.priv j * Complex.normSq ⟪h_k, F.priv j⟫_ℂ) + σ2 := rfl

/-- Total received power `T_{c,k} = p_c |h_k^H f_c|^2 + I_{c,k}` at user `k` (Eq. (11a)). -/
def totalCommonPower {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) : ℝ :=
  commonSignalPower h_k p F + interfCommonPower σ2 h_k p F

/-- Definitional equality for `totalCommonPower`. -/
theorem totalCommonPower_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) :
    totalCommonPower σ2 h_k p F = commonSignalPower h_k p F + interfCommonPower σ2 h_k p F := rfl

/-- Post-SIC received power `T_{p,k} = I_{c,k}` for decoding the private stream at user `k`
(Eq. (11b)). -/
def totalPrivatePower {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) : ℝ :=
  interfCommonPower σ2 h_k p F

/-- Definitional equality for `totalPrivatePower`. -/
theorem totalPrivatePower_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) :
    totalPrivatePower σ2 h_k p F = interfCommonPower σ2 h_k p F := rfl

/-- Identity `T_{p,k} = T_{c,k} - p_c |h_k^H f_c|^2` (Eq. (11b)). -/
theorem totalPrivatePower_eq_totalCommonPower_sub {N K : ℕ} (σ2 : ℝ)
    (h_k : EuclideanSpace ℂ (Fin N)) (p : PowerAllocation K) (F : RISPrecoder N K) :
    totalPrivatePower σ2 h_k p F = totalCommonPower σ2 h_k p F - commonSignalPower h_k p F := by
  rw [totalPrivatePower_def, totalCommonPower_def]
  ring

/-- Identity `I_{p,k} = T_{p,k} - p_k |h_k^H f_k|^2` (Eq. (11c)). -/
theorem interfPrivatePower_eq_totalPrivatePower_sub {N K : ℕ} (σ2 : ℝ)
    (h_k : EuclideanSpace ℂ (Fin N)) (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    interfPrivatePower σ2 h_k p F k =
      totalPrivatePower σ2 h_k p F - privateSignalPower h_k p F k := by
  rw [interfPrivatePower_def, totalPrivatePower_def, interfCommonPower_def, privateSignalPower_def]
  have hsum := Finset.add_sum_erase Finset.univ
    (fun j : Fin K => p.priv j * Complex.normSq ⟪h_k, F.priv j⟫_ℂ) (Finset.mem_univ k)
  linarith

/-- Positivity of common-stream interference-plus-noise power `I_{c,k} > 0`. -/
theorem interfCommonPower_pos {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K} (hp : ∀ j, 0 ≤ p.priv j)
    (F : RISPrecoder N K) : 0 < interfCommonPower σ2 h_k p F := by
  rw [interfCommonPower_def]
  have hsum : 0 ≤ ∑ j : Fin K, p.priv j * Complex.normSq ⟪h_k, F.priv j⟫_ℂ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (Complex.normSq_nonneg _)
  linarith

/-- Positivity of private-stream interference-plus-noise power `I_{p,k} > 0`. -/
theorem interfPrivatePower_pos {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K} (hp : ∀ j, 0 ≤ p.priv j)
    (F : RISPrecoder N K) (k : Fin K) : 0 < interfPrivatePower σ2 h_k p F k := by
  rw [interfPrivatePower_def]
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k, p.priv j * Complex.normSq ⟪h_k, F.priv j⟫_ℂ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (Complex.normSq_nonneg _)
  linarith

/-- Positivity of total received power `T_{c,k} > 0`. -/
theorem totalCommonPower_pos {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp_c : 0 ≤ p.common) (hp : ∀ j, 0 ≤ p.priv j)
    (F : RISPrecoder N K) : 0 < totalCommonPower σ2 h_k p F := by
  rw [totalCommonPower_def]
  have hsig : 0 ≤ commonSignalPower h_k p F := mul_nonneg hp_c (Complex.normSq_nonneg _)
  linarith [interfCommonPower_pos hσ h_k hp F]

/-- Positivity of post-SIC private-stream received power `T_{p,k} > 0`. -/
theorem totalPrivatePower_pos {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K} (hp : ∀ j, 0 ≤ p.priv j)
    (F : RISPrecoder N K) : 0 < totalPrivatePower σ2 h_k p F :=
  interfCommonPower_pos hσ h_k hp F

/-! ### SINRs, Achievable Rates, Upper Bounds, and Continuity (Eqs. (3)–(4)) -/

/-- Common-stream SINR `γ_{c,k} = p_c |h_k^H f_c|^2 / (∑_{j ∈ K} p_j |h_k^H f_j|^2 + σ^2)`
at user `k` (Eq. (4a)). -/
def commonSINR {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) : ℝ :=
  commonSignalPower h_k p F / interfCommonPower σ2 h_k p F

/-- Definitional equality for `commonSINR`. -/
theorem commonSINR_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) :
    commonSINR σ2 h_k p F = commonSignalPower h_k p F / interfCommonPower σ2 h_k p F := rfl

/-- Private-stream SINR `γ_{p,k} = p_k |h_k^H f_k|^2 / (∑_{j ≠ k} p_j |h_k^H f_j|^2 + σ^2)`
at user `k` (Eq. (4b)). -/
def privateSINR {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) : ℝ :=
  privateSignalPower h_k p F k / interfPrivatePower σ2 h_k p F k

/-- Definitional equality for `privateSINR`. -/
theorem privateSINR_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    privateSINR σ2 h_k p F k =
      privateSignalPower h_k p F k / interfPrivatePower σ2 h_k p F k := rfl

/-- Achievable common-stream rate `R_{c,k} = log_2(1 + γ_{c,k})` at user `k` (Eq. (3)). -/
def commonRate {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) : ℝ :=
  Real.logb 2 (1 + commonSINR σ2 h_k p F)

/-- Definitional equality for `commonRate`. -/
theorem commonRate_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) :
    commonRate σ2 h_k p F = Real.logb 2 (1 + commonSINR σ2 h_k p F) := rfl

/-- Achievable private-stream rate `R_{p,k} = log_2(1 + γ_{p,k})` at user `k` (Eq. (3)). -/
def privateRate {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + privateSINR σ2 h_k p F k)

/-- Definitional equality for `privateRate`. -/
theorem privateRate_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    privateRate σ2 h_k p F k = Real.logb 2 (1 + privateSINR σ2 h_k p F k) := rfl

/-- Achievable total rate `R_{k,sum} = C_k + R_{p,k}` of user `k` (Section II.A). -/
def userSumRate {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) (k : Fin K) : ℝ :=
  c.rate k + privateRate σ2 h_k p F k

/-- Definitional equality for `userSumRate`. -/
theorem userSumRate_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) (k : Fin K) :
    userSumRate σ2 h_k p F c k = c.rate k + privateRate σ2 h_k p F k := rfl

/-- Instantaneous weighted sum rate `∑_{k ∈ K} u_k (C_k + R_{p,k})` across all users. -/
def weightedSumRate {N K : ℕ} (σ2 : ℝ) (u : Fin K → ℝ) (h : ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) : ℝ :=
  ∑ k : Fin K, u k * userSumRate σ2 (h k) p F c k

/-- Definitional equality for `weightedSumRate`. -/
theorem weightedSumRate_def {N K : ℕ} (σ2 : ℝ) (u : Fin K → ℝ) (h : ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) :
    weightedSumRate σ2 u h p F c = ∑ k : Fin K, u k * userSumRate σ2 (h k) p F c k := rfl

/-- Nonnegativity of `commonSINR` under nonnegative powers and noise variance. -/
theorem commonSINR_nonneg {N K : ℕ} {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp_c : 0 ≤ p.common) (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) :
    0 ≤ commonSINR σ2 h_k p F := by
  rw [commonSINR_def]
  exact div_nonneg (mul_nonneg hp_c (Complex.normSq_nonneg _))
    (add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (Complex.normSq_nonneg _)) hσ)

/-- Nonnegativity of `privateSINR` under nonnegative private powers and noise variance. -/
theorem privateSINR_nonneg {N K : ℕ} {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (k : Fin K) :
    0 ≤ privateSINR σ2 h_k p F k := by
  rw [privateSINR_def]
  exact div_nonneg (mul_nonneg (hp k) (Complex.normSq_nonneg _))
    (add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (Complex.normSq_nonneg _)) hσ)

/-- Nonnegativity of `commonRate` under nonnegative powers and noise variance. -/
theorem commonRate_nonneg {N K : ℕ} {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp_c : 0 ≤ p.common) (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) :
    0 ≤ commonRate σ2 h_k p F :=
  Real.logb_nonneg (by norm_num) (by linarith [commonSINR_nonneg hσ h_k hp_c hp F])

/-- Nonnegativity of `privateRate` under nonnegative private powers and noise variance. -/
theorem privateRate_nonneg {N K : ℕ} {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (k : Fin K) :
    0 ≤ privateRate σ2 h_k p F k :=
  Real.logb_nonneg (by norm_num) (by linarith [privateSINR_nonneg hσ h_k hp F k])

/-- Ratio identity `R_{c,k} = log_2(T_{c,k} / I_{c,k})` for positive noise variance. -/
theorem commonRate_eq_logb_total_div_interf {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K} (hp : ∀ j, 0 ≤ p.priv j)
    (F : RISPrecoder N K) :
    commonRate σ2 h_k p F =
      Real.logb 2 (totalCommonPower σ2 h_k p F / interfCommonPower σ2 h_k p F) := by
  have hpos : 0 < interfCommonPower σ2 h_k p F := interfCommonPower_pos hσ h_k hp F
  rw [commonRate_def, commonSINR_def, totalCommonPower_def]
  congr 1
  field_simp [hpos.ne']
  rw [add_comm]

/-- Ratio identity `R_{p,k} = log_2(T_{p,k} / I_{p,k})` for positive noise variance. -/
theorem privateRate_eq_logb_total_div_interf {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K} (hp : ∀ j, 0 ≤ p.priv j)
    (F : RISPrecoder N K) (k : Fin K) :
    privateRate σ2 h_k p F k =
      Real.logb 2 (totalPrivatePower σ2 h_k p F / interfPrivatePower σ2 h_k p F k) := by
  have hpos : 0 < interfPrivatePower σ2 h_k p F k := interfPrivatePower_pos hσ h_k hp F k
  have hsub := interfPrivatePower_eq_totalPrivatePower_sub σ2 h_k p F k
  rw [privateRate_def, privateSINR_def]
  congr 1
  field_simp [hpos.ne']
  linarith

private lemma normSq_inner_le_of_norm_sq_le {N : ℕ}
    (h_k v : EuclideanSpace ℂ (Fin N)) (hv : ‖v‖ ^ 2 ≤ N) :
    Complex.normSq ⟪h_k, v⟫_ℂ ≤ N * ‖h_k‖ ^ 2 := by
  have hcs : ‖⟪h_k, v⟫_ℂ‖ ≤ ‖h_k‖ * ‖v‖ := norm_inner_le_norm h_k v
  have hsq : Complex.normSq ⟪h_k, v⟫_ℂ ≤ (‖h_k‖ * ‖v‖) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact sq_le_sq' (by linarith [norm_nonneg ⟪h_k, v⟫_ℂ]) hcs
  calc Complex.normSq ⟪h_k, v⟫_ℂ
      ≤ ‖h_k‖ ^ 2 * ‖v‖ ^ 2 := by linarith
    _ ≤ ‖h_k‖ ^ 2 * N := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    _ = N * ‖h_k‖ ^ 2 := mul_comm _ _

private lemma sinr_le_bound_of_le {N : ℕ} {σ2 P_t sig denom : ℝ} (hσ : 0 < σ2)
    (h_k v : EuclideanSpace ℂ (Fin N)) {p_sig : ℝ} (hp0 : 0 ≤ p_sig) (hpP : p_sig ≤ P_t)
    (hv : ‖v‖ ^ 2 ≤ N) (hsig : sig = p_sig * Complex.normSq ⟪h_k, v⟫_ℂ)
    (hdenom : σ2 ≤ denom) :
    sig / denom ≤ P_t * N * ‖h_k‖ ^ 2 / σ2 := by
  rw [hsig]
  have hnum_nonneg : 0 ≤ p_sig * Complex.normSq ⟪h_k, v⟫_ℂ :=
    mul_nonneg hp0 (Complex.normSq_nonneg _)
  have hinner : Complex.normSq ⟪h_k, v⟫_ℂ ≤ N * ‖h_k‖ ^ 2 :=
    normSq_inner_le_of_norm_sq_le h_k v hv
  have hnum_le : p_sig * Complex.normSq ⟪h_k, v⟫_ℂ ≤ P_t * N * ‖h_k‖ ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul hpP hinner (Complex.normSq_nonneg _) (hp0.trans hpP)
  exact (div_le_div_of_nonneg_left hnum_nonneg hσ hdenom).trans
    (div_le_div_of_nonneg_right hnum_le hσ.le)

/-- Upper bound `γ_{c,k} ≤ P_t N ‖h_k‖^2 / σ^2` for feasible power allocations and
unit-modulus RIS precoders. -/
theorem commonSINR_le_bound {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) :
    commonSINR σ2 h_k p F ≤ P_t * N * ‖h_k‖ ^ 2 / σ2 := by
  have hdenom_ge : σ2 ≤ interfCommonPower σ2 h_k p F := by
    rw [interfCommonPower_def]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
      mul_nonneg (hp.2.1 j) (Complex.normSq_nonneg ⟪h_k, F.priv j⟫_ℂ)]
  exact sinr_le_bound_of_le hσ h_k F.common hp.1 (PowerAllocation.common_le hp)
    (RISPrecoder.norm_common_sq_le hF) (commonSignalPower_def h_k p F) hdenom_ge

/-- Upper bound `γ_{p,k} ≤ P_t N ‖h_k‖^2 / σ^2` for feasible power allocations and
unit-modulus RIS precoders. -/
theorem privateSINR_le_bound {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (k : Fin K) :
    privateSINR σ2 h_k p F k ≤ P_t * N * ‖h_k‖ ^ 2 / σ2 := by
  have hdenom_ge : σ2 ≤ interfPrivatePower σ2 h_k p F k := by
    rw [interfPrivatePower_def]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase k) =>
      mul_nonneg (hp.2.1 j) (Complex.normSq_nonneg ⟪h_k, F.priv j⟫_ℂ)]
  exact sinr_le_bound_of_le hσ h_k (F.priv k) (hp.2.1 k) (PowerAllocation.priv_le hp k)
    (RISPrecoder.norm_priv_sq_le hF k) (privateSignalPower_def h_k p F k) hdenom_ge

/-- Logarithmic upper bound `R_{c,k} ≤ log_2(1 + P_t N ‖h_k‖^2 / σ^2)` for feasible power
allocations and unit-modulus RIS precoders. -/
theorem commonRate_le_logb_bound {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) :
    commonRate σ2 h_k p F ≤ Real.logb 2 (1 + P_t * N * ‖h_k‖ ^ 2 / σ2) := by
  rw [commonRate_def]
  exact Real.logb_le_logb_of_le (by norm_num)
    (by linarith [commonSINR_nonneg hσ.le h_k hp.1 hp.2.1 F])
    (by linarith [commonSINR_le_bound hσ h_k hp hF])

/-- Logarithmic upper bound `R_{p,k} ≤ log_2(1 + P_t N ‖h_k‖^2 / σ^2)` for feasible power
allocations and unit-modulus RIS precoders. -/
theorem privateRate_le_logb_bound {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (k : Fin K) :
    privateRate σ2 h_k p F k ≤ Real.logb 2 (1 + P_t * N * ‖h_k‖ ^ 2 / σ2) := by
  rw [privateRate_def]
  exact Real.logb_le_logb_of_le (by norm_num)
    (by linarith [privateSINR_nonneg hσ.le h_k hp.2.1 F k])
    (by linarith [privateSINR_le_bound hσ h_k hp hF k])

private lemma logb_two_one_add_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.logb 2 (1 + x) ≤ y / Real.log 2 := by
  rw [Real.logb, div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))]
  exact (by simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x) :
    Real.log (1 + x) ≤ x).trans hxy

/-- Linear-in-`‖h_k‖^2` upper bound `R_{c,k} ≤ P_t N ‖h_k‖^2 / (σ^2 ln 2)` for feasible power
allocations and unit-modulus RIS precoders. -/
theorem commonRate_le_linear_bound {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) :
    commonRate σ2 h_k p F ≤ P_t * N * ‖h_k‖ ^ 2 / (σ2 * Real.log 2) := by
  rw [commonRate_def, ← div_div]
  exact logb_two_one_add_le (commonSINR_nonneg hσ.le h_k hp.1 hp.2.1 F)
    (commonSINR_le_bound hσ h_k hp hF)

/-- Linear-in-`‖h_k‖^2` upper bound `R_{p,k} ≤ P_t N ‖h_k‖^2 / (σ^2 ln 2)` for feasible power
allocations and unit-modulus RIS precoders. -/
theorem privateRate_le_linear_bound {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (k : Fin K) :
    privateRate σ2 h_k p F k ≤ P_t * N * ‖h_k‖ ^ 2 / (σ2 * Real.log 2) := by
  rw [privateRate_def, ← div_div]
  exact logb_two_one_add_le (privateSINR_nonneg hσ.le h_k hp.2.1 F k)
    (privateSINR_le_bound hσ h_k hp hF k)

private lemma continuous_inner_normSq {N K : ℕ} (h_k : EuclideanSpace ℂ (Fin N))
    {f : RISPrecoder N K → EuclideanSpace ℂ (Fin N)} (hf : Continuous f) :
    Continuous (fun q : PowerAllocation K × RISPrecoder N K =>
      Complex.normSq ⟪h_k, f q.2⟫_ℂ) :=
  Complex.continuous_normSq.comp (continuous_const.inner (hf.comp continuous_snd))

private lemma continuous_privSum {N K : ℕ} (s : Finset (Fin K))
    (h_k : EuclideanSpace ℂ (Fin N)) :
    Continuous (fun q : PowerAllocation K × RISPrecoder N K =>
      ∑ j ∈ s, q.1.priv j * Complex.normSq ⟪h_k, q.2.priv j⟫_ℂ) :=
  continuous_finset_sum' s
    (fun j (q : PowerAllocation K × RISPrecoder N K) =>
      q.1.priv j * Complex.normSq ⟪h_k, q.2.priv j⟫_ℂ)
    fun j _ => ((PowerAllocation.continuous_priv j).comp continuous_fst).mul
      (continuous_inner_normSq h_k (RISPrecoder.continuous_priv j))

private lemma continuousOn_logb_one_add_div {α : Type*} [TopologicalSpace α]
    {num den : α → ℝ} {s : Set α} (hnum : Continuous num) (hden : Continuous den)
    (hpos : ∀ x ∈ s, 0 < den x) (hnonneg : ∀ x ∈ s, 0 ≤ num x / den x) :
    ContinuousOn (fun x => Real.logb 2 (1 + num x / den x)) s := by
  have hdiv : ContinuousOn (fun x => num x / den x) s :=
    hnum.continuousOn.div hden.continuousOn fun x hx => (hpos x hx).ne'
  refine (continuous_const.continuousOn.add hdiv).logb fun x hx => ?_
  have hx' := hnonneg x hx
  simp only [Pi.add_apply]
  linarith

/-- Continuity of the common-stream rate `(p, F) ↦ commonRate σ2 h_k p F` on the nonnegative
power orthant of `PowerAllocation K × RISPrecoder N K`. -/
theorem continuous_commonRate {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) :
    ContinuousOn
      (fun q : PowerAllocation K × RISPrecoder N K => commonRate σ2 h_k q.1 q.2)
      {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} :=
  continuousOn_logb_one_add_div
    ((PowerAllocation.continuous_common.comp continuous_fst).mul
      (continuous_inner_normSq h_k RISPrecoder.continuous_common))
    ((continuous_privSum Finset.univ h_k).add continuous_const)
    (fun q hq => interfCommonPower_pos hσ h_k hq.2 q.2)
    (fun q hq => commonSINR_nonneg hσ.le h_k hq.1 hq.2 q.2)

/-- Continuity of the private-stream rate `(p, F) ↦ privateRate σ2 h_k p F k` on the
nonnegative power orthant of `PowerAllocation K × RISPrecoder N K`. -/
theorem continuous_privateRate {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    ContinuousOn
      (fun q : PowerAllocation K × RISPrecoder N K => privateRate σ2 h_k q.1 q.2 k)
      {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} :=
  continuousOn_logb_one_add_div
    (((PowerAllocation.continuous_priv k).comp continuous_fst).mul
      (continuous_inner_normSq h_k (RISPrecoder.continuous_priv k)))
    ((continuous_privSum (Finset.univ.erase k) h_k).add continuous_const)
    (fun q hq => interfPrivatePower_pos hσ h_k hq.2 q.2 k)
    (fun q hq => privateSINR_nonneg hσ.le h_k hq.2 q.2 k)

end

end Papers.arxiv_2307_12307
