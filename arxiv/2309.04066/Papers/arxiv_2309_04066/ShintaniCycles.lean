module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Athaide, Emma Cardwell, Christina
   Thompson, "Class Number Formulas for Certain Biquadratic Fields", arXiv:2309.04066,
   https://arxiv.org/abs/2309.04066. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AlgebraicIntegers.PisotExpansion.QuadraticUnit
public import Papers.arxiv_2309_04066.Discriminant
public import Papers.arxiv_2309_04066.ShintaniSet

import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Shintani Cycles, Base-$\varepsilon_F$ Expansions, and Hecke Character Orthogonality

Formalization of Sections 4.1–4.2 and the cycle-invariance and character-orthogonality
preliminaries of Section 4.3 of Elizabeth Athaide, Emma Cardwell, and Christina Thompson,
*Class Number Formulas for Certain Biquadratic Fields* (arXiv:2309.04066v1).

## Main declarations

- `posUnitToAdjoin`, `invPQuotientMulAction`, `instMulActionPosUnitsShintaniSet`,
  `fundPosUnitPos`, `shintaniStep`, `shintaniCycle`, `shintaniCycleFinset`,
  `posUnit_smul_sub_mul_mem_adjoin`, `shintaniProj_posUnit_smul` (`equivariance`),
  `posUnit_smul_mem_ker_shintaniProj_iff` (Rem. 4.2): action of
  $\mathcal{O}_F^{\times,+} = \langle \varepsilon_F \rangle$ on $R_{F,p}$.
- `shintaniCoord₁_fundPosUnitPos_smul`, `shintaniCoord₂_fundPosUnitPos_smul`,
  `shintaniStep_eq_mul_add_shift`, `fundPosUnitPos_smul_shift_unique` (`prop:abbounds`),
  `ceil_emb_fundPosUnit_eq_trace` (`prop:eps=trace`), `floor_emb_fundPosUnit_eq_trace_sub_one`.
- `isTotallyPositive_shintaniSet`, `emb_shintaniSet_pos`, `isPisot_emb_fundPosUnit`,
  `greedyStartExp_shintaniSet_le_one`, `mem_adjoin_of_finite_base_expansion` (`finite_ep_exp`),
  `eventuallyPeriodic_greedyDigits_shintaniSet`,
  `greedyDigitAt_fundPosUnitPos_smul_eventually_shift`, `minimalBasePeriod_posUnit_smul`,
  `periodSeq_posUnit_smul_cyclic_shift` (`same_repeating_part`).
- `epsModOrder`, `invPBasePeriod`, `shintaniCycleEquivFin`, `epsModOrder_dvd_card_cycle`,
  `card_cycle_eq_epsModOrder_of_pow_sub_one_mul_mem`,
  `card_cycle_eq_epsModOrder_of_pow_sub_one_mem_span_tp`,
  `card_cycle_eq_epsModOrder_of_coordT_natAbs_eq_one`,
  `card_cycle_eq_epsModOrder_of_coordT_eq_one` (`same_cycle_length`),
  `card_cycle_eq_minimalBasePeriod`, `card_cycle_shintaniInvP_eq_invPBasePeriod`,
  `minimalBasePeriod_eq_epsModOrder_of_coordT_natAbs_eq_one` (`orbit_length_is_cycle_length`),
  `sum_coords_shintaniCycle_eq_card`, `sum_coords_shintaniCycle_eq_epsModOrder`
  (`sum_of_a_cycle_is_l`), `heckeCharKF_span_posUnit_smul`, `heckeCharKF_span_eq_zero_of_mem_ker`,
  `sum_heckeCharKF_shintaniSet_eq_zero`.

## Source correspondence

- Sections 4.1–4.2 and Section 4.3 preliminaries of
  `ATHAIDE_CARDWELL_THOMPSON.tex` (lines 571–870).

## Formalization Notes

- Lemma `same_cycle_length` (lines 746–760) asserts $|C_r| = M$ for all $r \in R_{F,p} \setminus
  \mathcal{O}_F$. Unconditionally $M \mid |C_r|$, $|C_r| = P_r$, and $\sum_{r' \in C_r} (r_1' +
  r_2') = |C_r|$ hold for all $t \ge 1$; equality $|C_r| = M = \ell_{F,p}$ holds for all $r \notin
  \ker(\pi)$ under the sharp condition $\varepsilon_F^M - 1 \in t p \mathcal{O}_F$ (in particular
  whenever $|t| = 1$).
-/

public section

namespace Papers.arxiv_2309_04066

open NumberField Module
open scoped NumberField nonZeroDivisors

private lemma coe_zpow_unit {F : Type*} [Field F] (u : (𝓞 F)ˣ) (k : ℤ) :
    (((u ^ k : (𝓞 F)ˣ) : 𝓞 F) : F) = ((u : 𝓞 F) : F) ^ k := by
  change ((Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ k) : Fˣ) : F) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]; rfl

/-! ### 1. Shintani cycle group action and equivariance (Section 4.1) -/

section CycleAction

variable {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
  {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
  (ι : F →+* ℝ)
include hd1 hdsf hθd hFgen ι

private lemma emb_fundPosUnit_sq :
    (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) ^ 2 =
      (Algebra.trace ℤ (𝓞 F) (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : ℝ) *
        ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) - 1 := by
  let ε : 𝓞 F := (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F)
  have htr : (Algebra.trace ℤ (𝓞 F) ε : ℝ) =
      ι (ε : F) + conjRealEmb hd1 hdsf hθd hFgen ι (ε : F) := by
    have hr : (Algebra.trace ℤ (𝓞 F) ε : ℝ) = ((Algebra.trace ℚ F (ε : F) : ℚ) : ℝ) := by
      exact_mod_cast (Algebra.coe_trace_int ε : (Algebra.trace ℤ (𝓞 F) ε : ℚ) = _)
    rw [hr, trace_eq_add_conjRealEmb hd1 hdsf hθd hFgen ι]
  have hne : ι (ε : F) ≠ 0 :=
    (zero_lt_one.trans (one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι)).ne'
  rw [htr, conjRealEmb_fundPosUnit hd1 hdsf hθd hFgen ι]; field_simp; ring

private lemma fundPosUnit_sq :
    ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) ^ 2 =
      (Algebra.trace ℤ (𝓞 F) (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) *
        ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) - 1 :=
  ι.injective (by simpa [map_pow, map_sub, map_mul, map_intCast, map_one] using
    emb_fundPosUnit_sq hd1 hdsf hθd hFgen ι)

private lemma fundPosUnit_sq_rat :
    ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) ^ 2 =
      (Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) : F) *
        ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) - 1 := by
  have hq : (Algebra.trace ℤ (𝓞 F) (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : ℚ) =
      Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := Algebra.coe_trace_int _
  rw [← hq, Rat.cast_intCast]; exact fundPosUnit_sq hd1 hdsf hθd hFgen ι

private lemma three_le_trFundPosUnit :
    3 ≤ Algebra.trace ℤ (𝓞 F) (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) := by
  have := two_lt_trFundPosUnit hd1 hdsf hθd hFgen ι; omega

private lemma mem_adjoin_of_mem_posUnitsSubgroup (u : posUnitsSubgroup F) :
    ((u.1 : 𝓞 F) : F) ∈ Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)} := by
  let ε := fundPosUnit hd1 hdsf hθd hFgen ι
  have hu : u.1 ∈ Subgroup.zpowers ε := by
    rw [zpowers_fundPosUnit_eq hd1 hdsf hθd hFgen ι]; exact u.2
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu
  rw [← hk, coe_zpow_unit]
  have hε : ((ε : 𝓞 F) : F) ∈ Algebra.adjoin ℤ {((ε : 𝓞 F) : F)} :=
    Algebra.self_mem_adjoin_singleton ℤ _
  have hinv_eq : (((ε : 𝓞 F) : F))⁻¹ =
      (Algebra.trace ℤ (𝓞 F) (ε : 𝓞 F) : F) - ((ε : 𝓞 F) : F) := by
    have hne : ((ε : 𝓞 F) : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ε.ne_zero
    apply mul_right_cancel₀ hne
    rw [inv_mul_cancel₀ hne, sub_mul, ← sq, fundPosUnit_sq hd1 hdsf hθd hFgen ι]; ring
  have hinv : (((ε : 𝓞 F) : F))⁻¹ ∈ Algebra.adjoin ℤ {((ε : 𝓞 F) : F)} := by
    rw [hinv_eq, ← eq_intCast (algebraMap ℤ F)]; exact sub_mem (algebraMap_mem _ _) hε
  rcases le_or_gt 0 k with hk0 | hk0
  · lift k to ℕ using hk0; rw [zpow_natCast]; exact pow_mem hε k
  · have hneg : 0 ≤ -k := by omega
    lift -k to ℕ using hneg with n hn
    rw [show k = -(n : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem hinv n

/-- Canonical monoid homomorphism embedding `posUnitsSubgroup F` into `ℤ[ε_F]`. -/
noncomputable def posUnitToAdjoin :
    posUnitsSubgroup F →*
      Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)} where
  toFun u := ⟨((u.1 : 𝓞 F) : F), mem_adjoin_of_mem_posUnitsSubgroup hd1 hdsf hθd hFgen ι u⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
/-- Coercion of `posUnitToAdjoin u` to `F` equals `((u.1 : 𝓞 F) : F)`. -/
@[simp] theorem coe_posUnitToAdjoin (u : posUnitsSubgroup F) :
    ((posUnitToAdjoin hd1 hdsf hθd hFgen ι u :
      Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}) : F) =
      ((u.1 : 𝓞 F) : F) := (rfl)

/-- **Lemma 4.1**: well-defined group action of `posUnitsSubgroup F` on `(1/p) 𝒪_F ⧸ ℤ[ε_F]`. -/
@[instance_reducible] noncomputable def invPQuotientMulAction (p : ℕ) [NeZero p] :
    MulAction (posUnitsSubgroup F)
      ((invPSubmodule hd1 hdsf hθd hFgen ι p) ⧸ (adjoinSubmodule hd1 hdsf hθd hFgen ι p)) :=
  MulAction.compHom _ (posUnitToAdjoin hd1 hdsf hθd hFgen ι)
/-- Evaluation of `invPQuotientMulAction` on a coset `Submodule.Quotient.mk x`. -/
theorem invPQuotientMulAction_smul_mk (p : ℕ) [NeZero p] (u : posUnitsSubgroup F)
    (x : invPSubmodule hd1 hdsf hθd hFgen ι p) :
    (invPQuotientMulAction hd1 hdsf hθd hFgen ι p).smul u (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (posUnitToAdjoin hd1 hdsf hθd hFgen ι u • x) := (rfl)

/-- Group action of `posUnitsSubgroup F` on `shintaniSet` via `posUnitToAdjoin`. -/
noncomputable instance instMulActionPosUnitsShintaniSet (p : ℕ) [NeZero p] :
    MulAction (posUnitsSubgroup F) (shintaniSet F hd1 hdsf hθd hFgen ι p) :=
  MulAction.compHom _ (posUnitToAdjoin hd1 hdsf hθd hFgen ι)
/-- `u • r = posUnitToAdjoin u • r` on `shintaniSet`. -/
theorem posUnit_smul_def (p : ℕ) [NeZero p] (u : posUnitsSubgroup F)
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    u • r = posUnitToAdjoin hd1 hdsf hθd hFgen ι u • r := (rfl)
/-- `u • 0 = 0` in `shintaniSet`. -/
@[simp] theorem posUnit_smul_zero (p : ℕ) [NeZero p] (u : posUnitsSubgroup F) :
    u • (0 : shintaniSet F hd1 hdsf hθd hFgen ι p) = 0 := by rw [posUnit_smul_def, smul_zero]
/-- `u • r = 0 ↔ r = 0` in `shintaniSet`. -/
@[simp] theorem posUnit_smul_eq_zero_iff (p : ℕ) [NeZero p] (u : posUnitsSubgroup F)
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) : u • r = 0 ↔ r = 0 :=
  ⟨fun h ↦ by simpa [posUnit_smul_zero] using congrArg (u⁻¹ • ·) h,
   fun h ↦ by rw [h, posUnit_smul_zero]⟩

/-- The fundamental totally positive unit `ε_F` viewed as an element of `posUnitsSubgroup F`. -/
noncomputable def fundPosUnitPos : posUnitsSubgroup F :=
  ⟨fundPosUnit hd1 hdsf hθd hFgen ι,
    mem_posUnitsSubgroup.mpr (fundPosUnit_isTotallyPositive hd1 hdsf hθd hFgen ι)⟩
/-- Coercion of `fundPosUnitPos` to `(𝓞 F)ˣ` equals `fundPosUnit`. -/
@[simp] theorem coe_fundPosUnitPos :
    ((fundPosUnitPos hd1 hdsf hθd hFgen ι : posUnitsSubgroup F) : (𝓞 F)ˣ) =
      fundPosUnit hd1 hdsf hθd hFgen ι := (rfl)
/-- `fundPosUnitPos` generates `posUnitsSubgroup F` as a cyclic group. -/
theorem zpowers_fundPosUnitPos_eq_top :
    Subgroup.zpowers (fundPosUnitPos hd1 hdsf hθd hFgen ι) = ⊤ := by
  rw [eq_top_iff]; intro u _
  have hu : u.1 ∈ Subgroup.zpowers (fundPosUnit hd1 hdsf hθd hFgen ι) := by
    rw [zpowers_fundPosUnit_eq hd1 hdsf hθd hFgen ι]; exact u.2
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩

/-- One step `ε_F * r` of the Shintani cycle action on `R_{F,p}`. -/
noncomputable def shintaniStep (p : ℕ) [NeZero p] (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    shintaniSet F hd1 hdsf hθd hFgen ι p := fundPosUnitPos hd1 hdsf hθd hFgen ι • r
/-- Definitional unfolding of `shintaniStep`. -/
theorem shintaniStep_def (p : ℕ) [NeZero p] (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    shintaniStep hd1 hdsf hθd hFgen ι p r = fundPosUnitPos hd1 hdsf hθd hFgen ι • r := (rfl)
/-- The Shintani cycle `C_r = O_F^{×,+} * r` as a `Set` of elements of `R_{F,p}`. -/
noncomputable def shintaniCycle (p : ℕ) [NeZero p] (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    Set (shintaniSet F hd1 hdsf hθd hFgen ι p) := MulAction.orbit (posUnitsSubgroup F) r
/-- Definitional unfolding of `shintaniCycle`. -/
theorem shintaniCycle_def (p : ℕ) [NeZero p] (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    shintaniCycle hd1 hdsf hθd hFgen ι p r = MulAction.orbit (posUnitsSubgroup F) r := (rfl)
/-- Membership in `shintaniCycle` via integer powers of `fundPosUnitPos`. -/
theorem mem_shintaniCycle_iff_zpow (p : ℕ) [NeZero p]
    {r r' : shintaniSet F hd1 hdsf hθd hFgen ι p} :
    r' ∈ shintaniCycle hd1 hdsf hθd hFgen ι p r ↔
      ∃ k : ℤ, (fundPosUnitPos hd1 hdsf hθd hFgen ι ^ k) • r = r' := by
  rw [shintaniCycle_def, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨fundPosUnitPos hd1 hdsf hθd hFgen ι ^ k, hk⟩⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp
    (zpowers_fundPosUnitPos_eq_top hd1 hdsf hθd hFgen ι ▸ Subgroup.mem_top u)
  exact ⟨k, hu⟩
/-- The Shintani cycle `C_r` as a `Finset`. -/
noncomputable def shintaniCycleFinset (p : ℕ) [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) : Finset (shintaniSet F hd1 hdsf hθd hFgen ι p) :=
  by classical exact (shintaniCycle hd1 hdsf hθd hFgen ι p r).toFinset
/-- Membership characterization of `shintaniCycleFinset`. -/
@[simp] theorem mem_shintaniCycleFinset (p : ℕ) [NeZero p]
    {r r' : shintaniSet F hd1 hdsf hθd hFgen ι p} :
    r' ∈ shintaniCycleFinset hd1 hdsf hθd hFgen ι p r ↔
      r' ∈ shintaniCycle hd1 hdsf hθd hFgen ι p r := by classical simp [shintaniCycleFinset]
/-- Every element belongs to its own `shintaniCycleFinset`. -/
theorem self_mem_shintaniCycleFinset (p : ℕ) [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    r ∈ shintaniCycleFinset hd1 hdsf hθd hFgen ι p r :=
  (mem_shintaniCycleFinset hd1 hdsf hθd hFgen ι p).mpr (MulAction.mem_orbit_self r)
/-- Every `shintaniCycleFinset` has strictly positive cardinality. -/
theorem card_shintaniCycleFinset_pos (p : ℕ) [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    0 < (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card :=
  Finset.card_pos.mpr ⟨r, self_mem_shintaniCycleFinset hd1 hdsf hθd hFgen ι p r⟩

/-- `(u • r : F) - ((u.1 : 𝓞 F) : F) * (r : F) ∈ ℤ[ε_F]`. -/
theorem posUnit_smul_sub_mul_mem_adjoin (p : ℕ) [NeZero p] (u : posUnitsSubgroup F)
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    ((u • r : shintaniSet F hd1 hdsf hθd hFgen ι p) : F) - ((u.1 : 𝓞 F) : F) * (r : F) ∈
      Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)} := by
  simpa [posUnit_smul_def, coe_posUnitToAdjoin] using
    smul_sub_mul_mem_adjoin hd1 hdsf hθd hFgen ι p (posUnitToAdjoin hd1 hdsf hθd hFgen ι u) r

/-- **Lemma `equivariance`**: `shintaniProj` is equivariant for the `posUnitsSubgroup F`
action. -/
theorem shintaniProj_posUnit_smul (p : ℕ) [NeZero p] (u : posUnitsSubgroup F)
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    shintaniProj hd1 hdsf hθd hFgen ι p (u • r) =
      Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)}) (u.1 : 𝓞 F) *
        shintaniProj hd1 hdsf hθd hFgen ι p r := by
  rw [posUnit_smul_def, LinearMap.map_smul]
  have halg : algebraMap (Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)})
      (𝓞 F) (posUnitToAdjoin hd1 hdsf hθd hFgen ι u) = (u.1 : 𝓞 F) :=
    RingOfIntegers.coe_injective (by simp)
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply _ (𝓞 F) (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}),
    halg]; rfl

/-- **Remark 4.2**: `u • r ∈ ker(shintaniProj) ↔ r ∈ ker(shintaniProj)`. -/
theorem posUnit_smul_mem_ker_shintaniProj_iff (p : ℕ) [NeZero p] (u : posUnitsSubgroup F)
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    u • r ∈ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p) ↔
      r ∈ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p) := by
  have hfwd : ∀ (v : posUnitsSubgroup F) (x : shintaniSet F hd1 hdsf hθd hFgen ι p),
      x ∈ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p) →
        v • x ∈ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p) := fun v x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢; rw [shintaniProj_posUnit_smul, hx, mul_zero]
  exact ⟨fun h ↦ by simpa using hfwd u⁻¹ (u • r) h, hfwd u r⟩

end CycleAction

/-! ### 2. Explicit coordinate action (`prop:abbounds`) and trace-ceiling (`prop:eps=trace`) -/

section ExplicitAction

variable {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
  {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
  (ι : F →+* ℝ)
include hd1 hdsf hθd hFgen ι

private lemma fundPosUnitPos_smul_coords_aux {p : ℕ} [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    let T := Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
    shintaniCoord₁ (fundPosUnitPos hd1 hdsf hθd hFgen ι • r) = 1 - shintaniCoord₂ r ∧
      shintaniCoord₂ (fundPosUnitPos hd1 hdsf hθd hFgen ι • r) =
        Int.fract (shintaniCoord₁ r + shintaniCoord₂ r * T) := by
  let ε : F := ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
  let T : ℚ := Algebra.trace ℚ F ε
  let r₁ := shintaniCoord₁ r; let r₂ := shintaniCoord₂ r; let z₂ : ℤ := -⌊r₁ + r₂ * T⌋
  let s := fundPosUnitPos hd1 hdsf hθd hFgen ι • r
  have hεsq : ε ^ 2 = (T : F) * ε - 1 := fundPosUnit_sq_rat hd1 hdsf hθd hFgen ι
  have hmul : ε * (r : F) + (1 : F) + (z₂ : F) * ε =
      algebraMap ℚ F (1 - r₂) + algebraMap ℚ F (Int.fract (r₁ + r₂ * T)) * ε := by
    have hfr : Int.fract (r₁ + r₂ * T) = (r₁ + r₂ * T) + (z₂ : ℚ) := by
      have hf := Int.fract_add_floor (r₁ + r₂ * T)
      dsimp [z₂]; linarith
    rw [coe_eq_coords r, hfr]
    simp only [map_sub, map_add, map_mul, map_one, eq_ratCast, Rat.cast_intCast]
    linear_combination (r₂ : F) * hεsq
  have hsub : (s : F) - (algebraMap ℚ F (1 - r₂) +
      algebraMap ℚ F (Int.fract (r₁ + r₂ * T)) * ε) ∈ Algebra.adjoin ℤ {ε} := by
    rw [← hmul, show (s : F) - (ε * (r : F) + 1 + (z₂ : F) * ε) =
      ((s : F) - ε * (r : F)) - ((1 : F) + (z₂ : F) * ε) by ring]
    exact sub_mem (posUnit_smul_sub_mul_mem_adjoin hd1 hdsf hθd hFgen ι p
      (fundPosUnitPos hd1 hdsf hθd hFgen ι) r)
      ((mem_adjoin_fundPosUnit_iff hd1 hdsf hθd hFgen ι _).mpr ⟨1, z₂, by simp [ε]⟩)
  obtain ⟨a, b, hab⟩ := (mem_adjoin_fundPosUnit_iff hd1 hdsf hθd hFgen ι _).mp hsub
  have heq : algebraMap ℚ F (shintaniCoord₁ s - (1 - r₂)) +
      algebraMap ℚ F (shintaniCoord₂ s - Int.fract (r₁ + r₂ * T)) * ε =
      algebraMap ℚ F (a : ℚ) + algebraMap ℚ F (b : ℚ) * ε := by
    have hs := coe_eq_coords s
    simp only [map_sub, eq_ratCast, Rat.cast_intCast] at hs hab ⊢
    linear_combination -hs + hab
  obtain ⟨ha, hb⟩ := eq_of_rat_coords_eq hd1 hdsf hθd hFgen ι heq
  have ha0 : a = 0 := by
    have ha1 : (-1 : ℚ) < (a : ℚ) := by
      rw [← ha]; linarith [shintaniCoord₁_pos s, shintaniCoord₂_nonneg r]
    have ha2 : (a : ℚ) < 1 := by
      rw [← ha]; linarith [shintaniCoord₁_le_one s, shintaniCoord₂_lt_one r]
    have ha1' : (-1 : ℤ) < a := by exact_mod_cast ha1
    have ha2' : a < 1 := by exact_mod_cast ha2
    omega
  have hb0 : b = 0 := by
    have hb1 : (-1 : ℚ) < (b : ℚ) := by
      rw [← hb]; linarith [shintaniCoord₂_nonneg s, Int.fract_lt_one (r₁ + r₂ * T)]
    have hb2 : (b : ℚ) < 1 := by
      rw [← hb]; linarith [shintaniCoord₂_lt_one s, Int.fract_nonneg (r₁ + r₂ * T)]
    have hb1' : (-1 : ℤ) < b := by exact_mod_cast hb1
    have hb2' : b < 1 := by exact_mod_cast hb2
    omega
  exact ⟨sub_eq_zero.mp (by rw [ha, ha0]; simp), sub_eq_zero.mp (by rw [hb, hb0]; simp)⟩

/-- First coordinate of `ε_F • r` is `1 - shintaniCoord₂ r`. -/
theorem shintaniCoord₁_fundPosUnitPos_smul {p : ℕ} [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    shintaniCoord₁ (fundPosUnitPos hd1 hdsf hθd hFgen ι • r) = 1 - shintaniCoord₂ r :=
  (fundPosUnitPos_smul_coords_aux hd1 hdsf hθd hFgen ι r).1

/-- Second coordinate of `ε_F • r` is `Int.fract (r₁ + r₂ * Tr_{F/ℚ}(ε_F))`. -/
theorem shintaniCoord₂_fundPosUnitPos_smul {p : ℕ} [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    shintaniCoord₂ (fundPosUnitPos hd1 hdsf hθd hFgen ι • r) =
      Int.fract (shintaniCoord₁ r +
        shintaniCoord₂ r * Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) :=
  (fundPosUnitPos_smul_coords_aux hd1 hdsf hθd hFgen ι r).2

/-- Explicit shift formula for `ε_F • r` in `F`. -/
theorem shintaniStep_eq_mul_add_shift {p : ℕ} [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    ((fundPosUnitPos hd1 hdsf hθd hFgen ι • r :
      shintaniSet F hd1 hdsf hθd hFgen ι p) : F) =
      ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) * (r : F) + 1 +
        ((-⌊shintaniCoord₁ r + shintaniCoord₂ r *
          Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)⌋ : ℤ) : F) *
          ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := by
  have hεsq := fundPosUnit_sq_rat hd1 hdsf hθd hFgen ι
  rw [coe_eq_coords (fundPosUnitPos hd1 hdsf hθd hFgen ι • r),
    shintaniCoord₁_fundPosUnitPos_smul, shintaniCoord₂_fundPosUnitPos_smul, coe_eq_coords r,
    Int.fract]
  simp only [map_sub, map_add, map_mul, map_one, eq_ratCast, Rat.cast_intCast, Int.cast_neg]
  linear_combination -(shintaniCoord₂ r : F) * hεsq

/-- **Lemma `prop:abbounds`**: unique integer shift `(z₁, z₂)` and bounds `-Tr(ε_F) ≤ z₂ ≤ 0`. -/
theorem fundPosUnitPos_smul_shift_unique {p : ℕ} [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) {z₁ z₂ : ℤ}
    (hz : ((fundPosUnitPos hd1 hdsf hθd hFgen ι • r :
      shintaniSet F hd1 hdsf hθd hFgen ι p) : F) =
      ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) * (r : F) + (z₁ : F) +
        (z₂ : F) * ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) :
    z₁ = 1 ∧
      z₂ = -⌊shintaniCoord₁ r + shintaniCoord₂ r *
        Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)⌋ ∧
      -Algebra.trace ℤ (𝓞 F) (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) ≤ z₂ ∧ z₂ ≤ 0 := by
  let T : ℚ := Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
  let Tz : ℤ := Algebra.trace ℤ (𝓞 F) (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F)
  have hTq : (Tz : ℚ) = T := Algebra.coe_trace_int _
  have hTz_pos : 0 < Tz := by have := two_lt_trFundPosUnit hd1 hdsf hθd hFgen ι; omega
  have hT_pos : (0 : ℚ) < T := by rw [← hTq]; exact_mod_cast hTz_pos
  have hsh := shintaniStep_eq_mul_add_shift hd1 hdsf hθd hFgen ι r
  have heq : algebraMap ℚ F (z₁ : ℚ) + algebraMap ℚ F (z₂ : ℚ) *
        ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      algebraMap ℚ F (1 : ℚ) +
        algebraMap ℚ F ((-⌊shintaniCoord₁ r + shintaniCoord₂ r * T⌋ : ℤ) : ℚ) *
          ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := by
    simp only [eq_ratCast, Rat.cast_intCast, Rat.cast_one]; linear_combination -hz + hsh
  obtain ⟨h1, h2⟩ := eq_of_rat_coords_eq hd1 hdsf hθd hFgen ι heq
  have hfl_nn : 0 ≤ ⌊shintaniCoord₁ r + shintaniCoord₂ r * T⌋ :=
    Int.floor_nonneg.mpr (by nlinarith [shintaniCoord₁_pos r, shintaniCoord₂_nonneg r])
  have hfl_lt : ⌊shintaniCoord₁ r + shintaniCoord₂ r * T⌋ < Tz + 1 := Int.floor_lt.mpr (by
    push_cast; rw [hTq]; nlinarith [shintaniCoord₁_le_one r, shintaniCoord₂_lt_one r])
  have hz₁ : z₁ = 1 := by exact_mod_cast h1
  have hz₂ : z₂ = -⌊shintaniCoord₁ r + shintaniCoord₂ r * T⌋ := by exact_mod_cast h2
  exact ⟨hz₁, hz₂, by omega, by omega⟩

/-- **Lemma `prop:eps=trace`**: `⌈ι(ε_F)⌉ = Tr_{F/ℚ}(ε_F)`. -/
theorem ceil_emb_fundPosUnit_eq_trace :
    ⌈ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)⌉ =
      Algebra.trace ℤ (𝓞 F) (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) :=
  PisotExpansion.ceil_eq_trace (one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι)
    (emb_fundPosUnit_sq hd1 hdsf hθd hFgen ι)
/-- Companion floor identity `⌊ι(ε_F)⌋ = Tr_{F/ℚ}(ε_F) - 1`. -/
theorem floor_emb_fundPosUnit_eq_trace_sub_one :
    ⌊ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)⌋ =
      Algebra.trace ℤ (𝓞 F) (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) - 1 :=
  PisotExpansion.floor_eq_trace_sub_one (one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι)
    (emb_fundPosUnit_sq hd1 hdsf hθd hFgen ι)

end ExplicitAction

/-! ### 3. Base-`ε_F` Pisot expansions and `same_repeating_part` (Section 4.2) -/

section PisotExpansions

variable {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
  {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
  (ι : F →+* ℝ)
include hd1 hdsf hθd hFgen ι

/-- Every element of `shintaniSet` is totally positive in `F`. -/
theorem isTotallyPositive_shintaniSet {p : ℕ} (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    NumberField.IsTotallyPositive (r : F) := by
  rw [isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι, coe_eq_coords r]
  have hr₁ : (0 : ℝ) < (shintaniCoord₁ r : ℝ) := by exact_mod_cast shintaniCoord₁_pos r
  have hr₂ : (0 : ℝ) ≤ (shintaniCoord₂ r : ℝ) := by exact_mod_cast shintaniCoord₂_nonneg r
  have hε : 0 < ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) :=
    zero_lt_one.trans (one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι)
  simp only [map_add, map_mul, eq_ratCast, map_ratCast]
  refine ⟨by nlinarith, ?_⟩
  rw [conjRealEmb_fundPosUnit hd1 hdsf hθd hFgen ι]
  nlinarith [inv_pos.mpr hε]
/-- Every element of `shintaniSet` embeds positively under `ι`. -/
theorem emb_shintaniSet_pos {p : ℕ} (r : shintaniSet F hd1 hdsf hθd hFgen ι p) : 0 < ι (r : F) :=
  ((isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι (r : F)).mp
    (isTotallyPositive_shintaniSet hd1 hdsf hθd hFgen ι r)).1
/-- The real image `ι(ε_F)` is a Pisot number (`TauCeti.IsPisot`). -/
theorem isPisot_emb_fundPosUnit :
    TauCeti.IsPisot (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) :=
  PisotExpansion.isPisot_of_sq_eq_mul_sub_one (one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι)
    (emb_fundPosUnit_sq hd1 hdsf hθd hFgen ι)

/-- The leading exponent of the base-`ε_F` expansion of any `r ∈ R_{F,p}` is at most `1`. -/
theorem greedyStartExp_shintaniSet_le_one {p : ℕ} (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    PisotExpansion.greedyStartExp (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))
      (ι (r : F)) ≤ 1 := by
  set ε : ℝ := ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
  have h1 : 1 < ε := one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι
  have hsq := emb_fundPosUnit_sq hd1 hdsf hθd hFgen ι
  have hm : (3 : ℝ) ≤ (Algebra.trace ℤ (𝓞 F) (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : ℝ) := by
    exact_mod_cast three_le_trFundPosUnit hd1 hdsf hθd hFgen ι
  have hr_lt : ι (r : F) < ε ^ (2 : ℤ) := by
    rw [coe_eq_coords r]; simp only [map_add, map_mul, eq_ratCast, map_ratCast]
    have hr₁ : (shintaniCoord₁ r : ℝ) ≤ 1 := by exact_mod_cast shintaniCoord₁_le_one r
    have hr₂ : (shintaniCoord₂ r : ℝ) < 1 := by exact_mod_cast shintaniCoord₂_lt_one r
    rw [show ε ^ (2 : ℤ) = ε ^ 2 by norm_cast]; nlinarith
  have hlt : PisotExpansion.greedyStartExp ε (ι (r : F)) < 2 :=
    (zpow_lt_zpow_iff_right₀ h1).mp
      ((PisotExpansion.zpow_greedyStartExp_le h1
        (emb_shintaniSet_pos hd1 hdsf hθd hFgen ι r)).trans_lt hr_lt)
  omega

/-- **Lemma `finite_ep_exp`**: any element of `F` with a finite base-`ε_F` expansion lies in
`ℤ[ε_F]`. -/
theorem mem_adjoin_of_finite_base_expansion {x : F} (s : Finset ℤ) (m : ℤ → ℤ)
    (hx : ι x = ∑ i ∈ s, (m i : ℝ) *
      (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) ^ i) :
    x ∈ Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)} := by
  have hmem : ι x ∈ Algebra.adjoin ℤ ({ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)} :
      Set ℝ) := hx ▸ PisotExpansion.mem_adjoin_int_of_finite_base_expansion
    (one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι) (emb_fundPosUnit_sq hd1 hdsf hθd hFgen ι) s m
  obtain ⟨u, v, huv⟩ := (PisotExpansion.mem_adjoin_int_iff
    (emb_fundPosUnit_sq hd1 hdsf hθd hFgen ι)).mp hmem
  exact (mem_adjoin_fundPosUnit_iff hd1 hdsf hθd hFgen ι x).mpr
    ⟨u, v, ι.injective (by simpa [map_add, map_mul, map_intCast] using huv)⟩

/-- Every element of `shintaniSet` has an eventually periodic greedy base-`ε_F` digit stream. -/
theorem eventuallyPeriodic_greedyDigits_shintaniSet (p : ℕ)
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    PisotExpansion.IsEventuallyPeriodic
      (fun n : ℕ ↦ PisotExpansion.greedyDigitAt
        (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) (ι (r : F)) (-n : ℤ)) := by
  let q₁ := shintaniCoord₁ r; let q₂ := shintaniCoord₂ r
  have hD : 0 < q₁.den * q₂.den := Nat.mul_pos q₁.pos q₂.pos
  have hreq : ι (r : F) =
      (((q₁.num * (q₂.den : ℤ) : ℤ) : ℝ) + ((q₂.num * (q₁.den : ℤ) : ℤ) : ℝ) *
        ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) / ((q₁.den * q₂.den : ℕ) : ℝ) := by
    rw [coe_eq_coords r]; simp only [map_add, map_mul, eq_ratCast, map_ratCast]
    have hq₁ : (q₁ : ℝ) = (q₁.num : ℝ) / (q₁.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den q₁).symm
    have hq₂ : (q₂ : ℝ) = (q₂.num : ℝ) / (q₂.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den q₂).symm
    have hd1_ne : (q₁.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.pos.ne'
    have hd2_ne : (q₂.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.pos.ne'
    dsimp [q₁, q₂] at hq₁ hq₂ ⊢; rw [hq₁, hq₂]; push_cast; field_simp
  exact PisotExpansion.eventuallyPeriodic_greedyDigits_of_lattice
    (one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι) (three_le_trFundPosUnit hd1 hdsf hθd hFgen ι)
    (emb_fundPosUnit_sq hd1 hdsf hθd hFgen ι) hD _ _
    (emb_shintaniSet_pos hd1 hdsf hθd hFgen ι r) hreq

private lemma greedyDigitAt_zpow_smul_eventually_shift {p : ℕ} [NeZero p]
    {r : shintaniSet F hd1 hdsf hθd hFgen ι p} (hr : r ≠ 0) (m : ℤ) :
    ∃ K : ℤ, ∀ k ≤ K,
      PisotExpansion.greedyDigitAt (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))
        (ι (((fundPosUnitPos hd1 hdsf hθd hFgen ι ^ m) • r :
          shintaniSet F hd1 hdsf hθd hFgen ι p) : F)) k =
      PisotExpansion.greedyDigitAt (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))
        (ι (r : F)) (k - m) := by
  set ε : ℝ := ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
  have h1 : 1 < ε := one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι
  have hsq := emb_fundPosUnit_sq hd1 hdsf hθd hFgen ι
  let u : posUnitsSubgroup F := fundPosUnitPos hd1 hdsf hθd hFgen ι ^ m
  have hu_coe : ι ((u.1 : 𝓞 F) : F) = ε ^ m := by
    have hz : ((u.1 : 𝓞 F) : F) = ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) ^ m := by
      simpa [u] using coe_zpow_unit (fundPosUnit hd1 hdsf hθd hFgen ι) m
    rw [hz, map_zpow₀]
  obtain ⟨u₀, v₀, huv⟩ := (mem_adjoin_fundPosUnit_iff hd1 hdsf hθd hFgen ι _).mp
    (posUnit_smul_sub_mul_mem_adjoin hd1 hdsf hθd hFgen ι p u r)
  have hsubR : ι (((u • r : shintaniSet F hd1 hdsf hθd hFgen ι p) : F)) - ε ^ m * ι (r : F) =
      (u₀ : ℝ) + (v₀ : ℝ) * ε := by
    simpa [map_sub, map_add, map_mul, map_intCast, hu_coe] using congrArg ι huv
  have hα_pos : 0 < ε ^ m * ι (r : F) :=
    mul_pos (zpow_pos (zero_lt_one.trans h1) m) (emb_shintaniSet_pos hd1 hdsf hθd hFgen ι r)
  have hα_not : ε ^ m * ι (r : F) ∉ Algebra.adjoin ℤ ({ε} : Set ℝ) := by
    intro hmem
    have hpow : ε ^ (-m) ∈ Algebra.adjoin ℤ ({ε} : Set ℝ) := by
      simpa using PisotExpansion.mem_adjoin_int_of_finite_base_expansion h1 hsq {-m} (fun _ ↦ 1)
    have hr_mem : ι (r : F) ∈ Algebra.adjoin ℤ ({ε} : Set ℝ) := by
      have hprod := mul_mem hpow hmem
      rwa [← mul_assoc, ← zpow_add₀ (zero_lt_one.trans h1).ne', neg_add_cancel, zpow_zero,
        one_mul] at hprod
    obtain ⟨a, b, hab⟩ := (PisotExpansion.mem_adjoin_int_iff hsq).mp hr_mem
    exact hr (eq_zero_of_coe_mem_adjoin hd1 hdsf hθd hFgen ι r
      ((mem_adjoin_fundPosUnit_iff hd1 hdsf hθd hFgen ι (r : F)).mpr
        ⟨a, b, ι.injective (by simpa [map_add, map_mul, map_intCast] using hab)⟩))
  obtain ⟨K, hK⟩ := PisotExpansion.greedyRemAt_eventually_eq_of_sub_mem_adjoin h1
    (three_le_trFundPosUnit hd1 hdsf hθd hFgen ι) hsq hα_pos
    (emb_shintaniSet_pos hd1 hdsf hθd hFgen ι (u • r)) hsubR hα_not
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [(hK k hk).2]
  have hsh := PisotExpansion.greedyDigitAt_zpow_mul h1
    (emb_shintaniSet_pos hd1 hdsf hθd hFgen ι r) m (k - m)
  rwa [sub_add_cancel] at hsh

/-- **Proposition `same_repeating_part` (explicit shift)**: for `r ≠ 0`, the base-`ε_F` digits of
`ε_F • r` eventually equal the digits of `r` shifted by one position. -/
theorem greedyDigitAt_fundPosUnitPos_smul_eventually_shift {p : ℕ} [NeZero p]
    {r : shintaniSet F hd1 hdsf hθd hFgen ι p} (hr : r ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N,
      PisotExpansion.greedyDigitAt (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))
        (ι ((fundPosUnitPos hd1 hdsf hθd hFgen ι • r :
          shintaniSet F hd1 hdsf hθd hFgen ι p) : F)) (-n : ℤ) =
      PisotExpansion.greedyDigitAt (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))
        (ι (r : F)) (-(n + 1 : ℕ) : ℤ) := by
  obtain ⟨K, hK⟩ := greedyDigitAt_zpow_smul_eventually_shift hd1 hdsf hθd hFgen ι hr 1
  refine ⟨(-K).toNat, fun n hn ↦ ?_⟩
  have h := hK (-n : ℤ) (by omega); rw [zpow_one] at h; rw [h]; congr 1; omega

/-- **Proposition `same_repeating_part` (period length)**: elements in the same Shintani cycle
have equal minimal base-`ε_F` period lengths. -/
theorem minimalBasePeriod_posUnit_smul {p : ℕ} [NeZero p] (u : posUnitsSubgroup F)
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    PisotExpansion.minimalBasePeriod (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))
      (ι ((u • r : shintaniSet F hd1 hdsf hθd hFgen ι p) : F)) =
    PisotExpansion.minimalBasePeriod (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))
      (ι (r : F)) := by
  by_cases hr : r = 0
  · subst hr; simp
  · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp
      (zpowers_fundPosUnitPos_eq_top hd1 hdsf hθd hFgen ι ▸ Subgroup.mem_top u)
    obtain ⟨K, hK⟩ := greedyDigitAt_zpow_smul_eventually_shift hd1 hdsf hθd hFgen ι hr m
    exact (PisotExpansion.minimalBasePeriod_eq_of_eventually_shift
      ⟨K, -m, fun k hk ↦ by simpa [sub_eq_add_neg] using hK k hk⟩).symm

/-- **Proposition `same_repeating_part` (cyclic shift)**: for every `r ∈ R_{F,p}` and
`u ∈ O_F^{×,+}`, the periodic tail sequence of `u • r` is a cyclic shift of that of `r`. -/
theorem periodSeq_posUnit_smul_cyclic_shift {p : ℕ} [NeZero p] (u : posUnitsSubgroup F)
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    ∃ s : ℕ, ∀ i : ℕ,
      PisotExpansion.periodSeq (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))
        (ι ((u • r : shintaniSet F hd1 hdsf hθd hFgen ι p) : F)) i =
      PisotExpansion.periodSeq (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))
        (ι (r : F))
        ((i + s) % PisotExpansion.minimalBasePeriod
          (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) (ι (r : F))) := by
  have hper := eventuallyPeriodic_greedyDigits_shintaniSet hd1 hdsf hθd hFgen ι p r
  by_cases hr : r = 0
  · subst hr
    exact ⟨0, fun i ↦ by rw [posUnit_smul_zero, add_zero,
      PisotExpansion.periodSeq_mod_minimalBasePeriod hper]⟩
  · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp
      (zpowers_fundPosUnitPos_eq_top hd1 hdsf hθd hFgen ι ▸ Subgroup.mem_top u)
    obtain ⟨K, hK⟩ := greedyDigitAt_zpow_smul_eventually_shift hd1 hdsf hθd hFgen ι hr m
    obtain ⟨s, -, hs⟩ := PisotExpansion.periodSeq_cyclic_shift_of_eventually_shift hper
      ⟨K, -m, fun k hk ↦ by simpa [sub_eq_add_neg] using hK k hk⟩
    exact ⟨s, hs⟩

end PisotExpansions

/-! ### 4. Cycle lengths, period lengths, and cycle coordinate sums -/

section CycleLengthsAndSums

variable {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
  {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
  (ι : F →+* ℝ)
include hd1 hdsf hθd hFgen ι

/-- The multiplicative order `M` of `ε_F mod p 𝒪_F` in `𝒪_F ⧸ p 𝒪_F`. -/
noncomputable def epsModOrder (p : ℕ) : ℕ :=
  orderOf (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)}) (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F))
/-- Definitional unfolding of `epsModOrder`. -/
theorem epsModOrder_def (p : ℕ) :
    epsModOrder hd1 hdsf hθd hFgen ι p =
      orderOf (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)})
        (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F)) := (rfl)
/-- The minimal period length `ℓ_{F,p}` of the base-`ε_F` expansion of `1 / p`. -/
noncomputable def invPBasePeriod (p : ℕ) : ℕ :=
  PisotExpansion.minimalBasePeriod (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))
    (1 / (p : ℝ))
/-- Definitional unfolding of `invPBasePeriod`. -/
theorem invPBasePeriod_def (p : ℕ) :
    invPBasePeriod hd1 hdsf hθd hFgen ι p =
      PisotExpansion.minimalBasePeriod (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))
        (1 / (p : ℝ)) := (rfl)

private lemma pow_sub_smul_eq_self {p : ℕ} [NeZero p]
    {r : shintaniSet F hd1 hdsf hθd hFgen ι p} {a b : ℕ} (hab : a ≤ b)
    (heq : (fundPosUnitPos hd1 hdsf hθd hFgen ι ^ a) • r =
      (fundPosUnitPos hd1 hdsf hθd hFgen ι ^ b) • r) :
    (fundPosUnitPos hd1 hdsf hθd hFgen ι ^ (b - a)) • r = r := by
  let g := fundPosUnitPos hd1 hdsf hθd hFgen ι
  have hmul : (g ^ a) • ((g ^ (b - a)) • r) = (g ^ a) • r := by
    rw [← mul_smul, ← pow_add, show a + (b - a) = b by omega]; exact heq.symm
  simpa [← mul_smul] using congrArg ((g ^ a)⁻¹ • ·) hmul

private lemma zpow_mul_smul_eq_self {p : ℕ} [NeZero p] {m : ℕ}
    {r : shintaniSet F hd1 hdsf hθd hFgen ι p}
    (hm : (fundPosUnitPos hd1 hdsf hθd hFgen ι ^ m) • r = r) (q : ℤ) :
    (fundPosUnitPos hd1 hdsf hθd hFgen ι ^ ((m : ℤ) * q)) • r = r := by
  let g := fundPosUnitPos hd1 hdsf hθd hFgen ι
  have hgn : ∀ n : ℕ, ((g ^ m) ^ n) • r = r := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [pow_succ', mul_smul, ih, hm]
  have hginv : (g ^ m)⁻¹ • r = r := by
    calc (g ^ m)⁻¹ • r = (g ^ m)⁻¹ • ((g ^ m) • r) := congrArg ((g ^ m)⁻¹ • ·) hm.symm
      _ = r := inv_smul_smul (g ^ m) r
  have hgn_inv : ∀ n : ℕ, (((g ^ m)⁻¹) ^ n) • r = r := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [pow_succ', mul_smul, ih, hginv]
  rw [zpow_mul, zpow_natCast]
  rcases le_or_gt 0 q with hq | hq
  · lift q to ℕ using hq; rw [zpow_natCast]; exact hgn q
  · have hneg : 0 ≤ -q := by omega
    lift -q to ℕ using hneg with n hn
    rw [show q = -(n : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]; exact hgn_inv n

private lemma pow_card_shintaniCycle_smul_and_equiv {p : ℕ} [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    let g := fundPosUnitPos hd1 hdsf hθd hFgen ι
    let L := (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card
    (g ^ L) • r = r ∧ (∀ n : ℕ, (g ^ n) • r = r ↔ L ∣ n) ∧
      Function.Bijective (fun i : Fin L ↦
        (⟨(g ^ (i : ℕ)) • r, (mem_shintaniCycleFinset hd1 hdsf hθd hFgen ι p).mpr
          ⟨g ^ (i : ℕ), rfl⟩⟩ : shintaniCycleFinset hd1 hdsf hθd hFgen ι p r)) := by
  classical
  let g := fundPosUnitPos hd1 hdsf hθd hFgen ι
  have hex : ∃ k : ℕ, 0 < k ∧ (g ^ k) • r = r := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (g ^ n) • r)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨j - i, by omega, pow_sub_smul_eq_self hd1 hdsf hθd hFgen ι hlt.le heq⟩
    · exact ⟨i - j, by omega, pow_sub_smul_eq_self hd1 hdsf hθd hFgen ι hgt.le heq.symm⟩
  let m : ℕ := Nat.find hex
  have hm_pos : 0 < m := (Nat.find_spec hex).1
  have hm_eq : (g ^ m) • r = r := (Nat.find_spec hex).2
  have hm_min : ∀ k : ℕ, 0 < k → (g ^ k) • r = r → m ≤ k := fun k hk hkeq ↦
    Nat.find_min' hex ⟨hk, hkeq⟩
  have hdiv : ∀ n : ℕ, (g ^ n) • r = r ↔ m ∣ n := fun n ↦
    ⟨fun hn ↦ by
      have hrem : (g ^ (n % m)) • r = r := by
        have hmul : (g ^ (m * (n / m))) • r = r := by
          have h := zpow_mul_smul_eq_self hd1 hdsf hθd hFgen ι hm_eq (n / m : ℕ)
          rwa [← Nat.cast_mul, zpow_natCast] at h
        rw [← Nat.mod_add_div n m, pow_add, mul_smul, hmul] at hn
        exact hn
      by_contra hndvd
      have hmod_pos : 0 < n % m :=
        Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
      exact (not_lt_of_ge (hm_min _ hmod_pos hrem)) (Nat.mod_lt n hm_pos),
    fun ⟨q, hq⟩ ↦ by
      have h := zpow_mul_smul_eq_self hd1 hdsf hθd hFgen ι hm_eq (q : ℤ)
      rw [← Nat.cast_mul, zpow_natCast] at h
      rwa [hq]⟩
  let f : Fin m → shintaniCycleFinset hd1 hdsf hθd hFgen ι p r := fun i ↦
    ⟨(g ^ (i : ℕ)) • r, (mem_shintaniCycleFinset hd1 hdsf hθd hFgen ι p).mpr ⟨g ^ (i : ℕ), rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun y ↦ ?_⟩
    · have heq : (g ^ (i : ℕ)) • r = (g ^ (j : ℕ)) • r := congrArg Subtype.val hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := hm_min _ (by omega) (pow_sub_smul_eq_self hd1 hdsf hθd hFgen ι hlt.le heq); omega
      · have := hm_min _ (by omega) (pow_sub_smul_eq_self hd1 hdsf hθd hFgen ι hgt.le heq.symm)
        omega
    · obtain ⟨k, hk⟩ := (mem_shintaniCycle_iff_zpow hd1 hdsf hθd hFgen ι p).mp
        ((mem_shintaniCycleFinset hd1 hdsf hθd hFgen ι p).mp y.2)
      have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
      have hrem_nn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hmZ.ne'
      have hrem_lt : (k % (m : ℤ)).toNat < m := by have := Int.emod_lt_of_pos k hmZ; omega
      refine ⟨⟨(k % (m : ℤ)).toNat, hrem_lt⟩, Subtype.ext ?_⟩
      change (g ^ (k % (m : ℤ)).toNat) • r = y.1
      rw [← hk, ← zpow_natCast, show ((k % (m : ℤ)).toNat : ℤ) = k % (m : ℤ) by omega]
      conv_rhs => rw [(Int.emod_add_mul_ediv k (m : ℤ)).symm, zpow_add, mul_smul,
        zpow_mul_smul_eq_self hd1 hdsf hθd hFgen ι hm_eq]
  have hm_eq_card : (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card = m := by
    have hcard := Fintype.card_of_bijective hf_bij
    rw [Fintype.card_fin, Fintype.card_coe] at hcard; exact hcard.symm
  dsimp only
  generalize hL : (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card = L
  rw [hL] at hm_eq_card; subst hm_eq_card
  exact ⟨hm_eq, hdiv, hf_bij⟩

/-- Bijection `Fin |C_r| ≃ C_r` sending `i ↦ (ε_F ^ i) • r`. -/
noncomputable def shintaniCycleEquivFin (p : ℕ) [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    Fin (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card ≃
      shintaniCycleFinset hd1 hdsf hθd hFgen ι p r :=
  Equiv.ofBijective _ (pow_card_shintaniCycle_smul_and_equiv hd1 hdsf hθd hFgen ι r).2.2
/-- Evaluation of `shintaniCycleEquivFin` at `i`. -/
@[simp] theorem coe_shintaniCycleEquivFin (p : ℕ) [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p)
    (i : Fin (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card) :
    (shintaniCycleEquivFin hd1 hdsf hθd hFgen ι p r i :
      shintaniSet F hd1 hdsf hθd hFgen ι p) =
      (fundPosUnitPos hd1 hdsf hθd hFgen ι ^ (i : ℕ)) • r := (rfl)
/-- Raising `fundPosUnitPos` to the cycle length fixes `r`. -/
theorem pow_card_shintaniCycle_smul (p : ℕ) [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    (fundPosUnitPos hd1 hdsf hθd hFgen ι ^
      (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card) • r = r :=
  (pow_card_shintaniCycle_smul_and_equiv hd1 hdsf hθd hFgen ι r).1
/-- `(fundPosUnitPos ^ n) • r = r` iff the cycle length divides `n`. -/
theorem pow_smul_eq_self_iff (p : ℕ) [NeZero p] (r : shintaniSet F hd1 hdsf hθd hFgen ι p)
    (n : ℕ) :
    (fundPosUnitPos hd1 hdsf hθd hFgen ι ^ n) • r = r ↔
      (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card ∣ n :=
  (pow_card_shintaniCycle_smul_and_equiv hd1 hdsf hθd hFgen ι r).2.1 n

private lemma pow_smul_eq_self_of_pow_sub_one_mul_mem {p : ℕ} [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) {n : ℕ}
    (hmem : (((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) ^ n - 1) * (r : F) ∈
      Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}) :
    (fundPosUnitPos hd1 hdsf hθd hFgen ι ^ n) • r = r := by
  let u : posUnitsSubgroup F := fundPosUnitPos hd1 hdsf hθd hFgen ι ^ n
  have h1 := posUnit_smul_sub_mul_mem_adjoin hd1 hdsf hθd hFgen ι p u r
  have hu_coe : ((u.1 : 𝓞 F) : F) = ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) ^ n := by
    simp [u]
  rw [hu_coe] at h1
  apply (shintaniSetEquivQuotient hd1 hdsf hθd hFgen ι p).injective
  rw [shintaniSetEquivQuotient_apply, shintaniSetEquivQuotient_apply, Submodule.Quotient.eq,
    mem_adjoinSubmodule_iff]
  change ((u • r : shintaniSet F hd1 hdsf hθd hFgen ι p) : F) - (r : F) ∈ _
  rw [show ((u • r : shintaniSet F hd1 hdsf hθd hFgen ι p) : F) - (r : F) =
    (((u • r : shintaniSet F hd1 hdsf hθd hFgen ι p) : F) -
      ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) ^ n * (r : F)) +
    (((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) ^ n - 1) * (r : F) by ring]
  exact add_mem h1 hmem

/-- **Lemma `same_cycle_length` (unconditional divisibility)**: for every nontrivial element
`r ∉ ker(shintaniProj)`, the order `M = epsModOrder p` divides the Shintani cycle length
`|C_r|`. -/
theorem epsModOrder_dvd_card_cycle {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hpinert : legendreSym p d = -1) {r : shintaniSet F hd1 hdsf hθd hFgen ι p}
    (hr : r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)) :
    epsModOrder hd1 hdsf hθd hFgen ι p ∣
      (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card := by
  have _ : (Ideal.span {(p : 𝓞 F)}).IsMaximal := isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert
  let _ : Field (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := Ideal.Quotient.field (Ideal.span {(p : 𝓞 F)})
  let L := (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card
  have hfix := congrArg (shintaniProj hd1 hdsf hθd hFgen ι p)
    (pow_card_shintaniCycle_smul hd1 hdsf hθd hFgen ι p r)
  rw [shintaniProj_posUnit_smul, show ((fundPosUnitPos hd1 hdsf hθd hFgen ι ^ L :
    posUnitsSubgroup F).1 : 𝓞 F) = (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) ^ L by simp,
    map_pow] at hfix
  have hne : shintaniProj hd1 hdsf hθd hFgen ι p r ≠ 0 := fun h0 ↦ hr (LinearMap.mem_ker.mpr h0)
  exact orderOf_dvd_iff_pow_eq_one.mpr (mul_right_cancel₀ hne (by simpa using hfix))

/-- **Lemma `same_cycle_length` (pointwise equality)**: for `r ∉ ker(shintaniProj)`,
`|C_r| = epsModOrder p` whenever `(ε_F ^ M - 1) * r ∈ ℤ[ε_F]`. -/
theorem card_cycle_eq_epsModOrder_of_pow_sub_one_mul_mem {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hpinert : legendreSym p d = -1) {r : shintaniSet F hd1 hdsf hθd hFgen ι p}
    (hr : r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p))
    (hmem : (((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) ^
        (epsModOrder hd1 hdsf hθd hFgen ι p) - 1) * (r : F) ∈
      Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}) :
    (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card =
      epsModOrder hd1 hdsf hθd hFgen ι p :=
  Nat.dvd_antisymm
    ((pow_smul_eq_self_iff hd1 hdsf hθd hFgen ι p r _).mp
      (pow_smul_eq_self_of_pow_sub_one_mul_mem hd1 hdsf hθd hFgen ι r hmem))
    (epsModOrder_dvd_card_cycle hd1 hdsf hθd hFgen ι hp7 hpinert hr)

/-- **Lemma `same_cycle_length` (sharp uniform criterion)**: if `ε_F ^ M - 1 ∈ t * p * 𝒪_F`, then
every nontrivial Shintani cycle has length `epsModOrder p`. -/
theorem card_cycle_eq_epsModOrder_of_pow_sub_one_mem_span_tp {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hpinert : legendreSym p d = -1)
    (hspan : (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) ^ (epsModOrder hd1 hdsf hθd hFgen ι p) - 1 ∈
      Ideal.span {((fundPosUnitCoordT hd1 hdsf hθd hFgen ι : 𝓞 F) * (p : 𝓞 F))})
    {r : shintaniSet F hd1 hdsf hθd hFgen ι p}
    (hr : r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)) :
    (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card =
      epsModOrder hd1 hdsf hθd hFgen ι p := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hspan
  obtain ⟨z, hz⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp
    ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p (r : F)).mp r.2).1
  have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpr : (p : F) * (r : F) = (z : F) := by
    rw [← hz, Algebra.smul_def, RingOfIntegers.coe_eq_algebraMap]; field_simp
  let wz : 𝓞 F := w * z
  have hsum := (basisThetaF hd1 hdsf hθd hFgen).sum_repr wz
  rw [Fin.sum_univ_two, basisThetaF_zero, basisThetaF_one, zsmul_eq_mul, zsmul_eq_mul,
    mul_one] at hsum
  let a : ℤ := (basisThetaF hd1 hdsf hθd hFgen).repr wz 0
  let b : ℤ := (basisThetaF hd1 hdsf hθd hFgen).repr wz 1
  let s := fundPosUnitCoordS hd1 hdsf hθd hFgen ι; let t := fundPosUnitCoordT hd1 hdsf hθd hFgen ι
  have hε : ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      (s : F) + (t : F) * (thetaF hd1 hdsf hθd : F) := by
    simpa [s, t] using congrArg (algebraMap (𝓞 F) F) (fundPosUnit_eq_coords hd1 hdsf hθd hFgen ι)
  have hmem : (((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) ^
      (epsModOrder hd1 hdsf hθd hFgen ι p) - 1) * (r : F) ∈
      Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)} := by
    refine (mem_adjoin_fundPosUnit_iff hd1 hdsf hθd hFgen ι _).mpr ⟨t * a - s * b, b, ?_⟩
    have hwF : (((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) ^
        (epsModOrder hd1 hdsf hθd hFgen ι p) - 1) = (t : F) * (p : F) * (w : F) := by
      simpa [t, map_sub, map_pow, map_mul, map_one, map_intCast, map_natCast,
        ← RingOfIntegers.coe_eq_algebraMap] using congrArg (algebraMap (𝓞 F) F) hw
    have hwzF : (wz : F) = (a : F) + (b : F) * (thetaF hd1 hdsf hθd : F) := by
      simpa [a, b, map_add, map_mul, map_intCast, ← RingOfIntegers.coe_eq_algebraMap] using
        congrArg (algebraMap (𝓞 F) F) hsum.symm
    have hmul_wz : (w : F) * (z : F) = (wz : F) := by simp [wz]
    rw [hwF, show (t : F) * (p : F) * (w : F) * (r : F) =
      (t : F) * ((w : F) * ((p : F) * (r : F))) by ring, hpr, hmul_wz, hwzF, hε]
    push_cast; ring
  exact card_cycle_eq_epsModOrder_of_pow_sub_one_mul_mem hd1 hdsf hθd hFgen ι hp7 hpinert hr hmem

/-- **Lemma `same_cycle_length` (`|t| = 1`)**: when `|fundPosUnitCoordT| = 1`, every nontrivial
Shintani cycle has length `epsModOrder p`. -/
theorem card_cycle_eq_epsModOrder_of_coordT_natAbs_eq_one {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hpinert : legendreSym p d = -1)
    (ht : (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs = 1)
    {r : shintaniSet F hd1 hdsf hθd hFgen ι p}
    (hr : r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)) :
    (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card =
      epsModOrder hd1 hdsf hθd hFgen ι p := by
  have hmem_p : (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) ^
      (epsModOrder hd1 hdsf hθd hFgen ι p) - 1 ∈ Ideal.span {(p : 𝓞 F)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, epsModOrder_def,
      pow_orderOf_eq_one, sub_self]
  have ht_unit : IsUnit (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : 𝓞 F) := by
    rcases Int.natAbs_eq_iff.mp ht with h1 | h1 <;> rw [h1]
    · simp
    · simp
  have hspan : Ideal.span {(p : 𝓞 F)} =
      Ideal.span {((fundPosUnitCoordT hd1 hdsf hθd hFgen ι : 𝓞 F) * (p : 𝓞 F))} := by
    rw [Ideal.span_singleton_mul_left_unit ht_unit]
  exact card_cycle_eq_epsModOrder_of_pow_sub_one_mem_span_tp hd1 hdsf hθd hFgen ι hp7 hpinert
    (hspan ▸ hmem_p) hr

/-- Specialization of `card_cycle_eq_epsModOrder_of_coordT_natAbs_eq_one` for `t = 1`. -/
theorem card_cycle_eq_epsModOrder_of_coordT_eq_one {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hpinert : legendreSym p d = -1)
    (ht : fundPosUnitCoordT hd1 hdsf hθd hFgen ι = 1)
    {r : shintaniSet F hd1 hdsf hθd hFgen ι p}
    (hr : r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)) :
    (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card =
      epsModOrder hd1 hdsf hθd hFgen ι p :=
  card_cycle_eq_epsModOrder_of_coordT_natAbs_eq_one hd1 hdsf hθd hFgen ι hp7 hpinert
    (by rw [ht]; rfl) hr

/-- **Lemma `orbit_length_is_cycle_length` (unconditional)**: for every nonzero `r ∈ R_{F,p}`,
`|C_r| = P_r` (`minimalBasePeriod`). -/
theorem card_cycle_eq_minimalBasePeriod {p : ℕ} [NeZero p]
    {r : shintaniSet F hd1 hdsf hθd hFgen ι p} (hr : r ≠ 0) :
    (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card =
      PisotExpansion.minimalBasePeriod (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))
        (ι (r : F)) := by
  let L := (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card
  let P := PisotExpansion.minimalBasePeriod (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))
    (ι (r : F))
  have hL_dvd_P : L ∣ P := by
    have hmemR := PisotExpansion.pow_minimalBasePeriod_mul_sub_mem_adjoin
      (one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι) (emb_fundPosUnit_sq hd1 hdsf hθd hFgen ι)
      (emb_shintaniSet_pos hd1 hdsf hθd hFgen ι r)
      (eventuallyPeriodic_greedyDigits_shintaniSet hd1 hdsf hθd hFgen ι p r)
    obtain ⟨u, v, huv⟩ := (PisotExpansion.mem_adjoin_int_iff
      (emb_fundPosUnit_sq hd1 hdsf hθd hFgen ι)).mp hmemR
    have hmemF : (((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) ^ P - 1) * (r : F) ∈
        Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)} :=
      (mem_adjoin_fundPosUnit_iff hd1 hdsf hθd hFgen ι _).mpr ⟨u, v, ι.injective (by
        simpa [sub_mul, one_mul, map_sub, map_add, map_mul, map_pow, map_intCast] using huv)⟩
    exact (pow_smul_eq_self_iff hd1 hdsf hθd hFgen ι p r P).mp
      (pow_smul_eq_self_of_pow_sub_one_mul_mem hd1 hdsf hθd hFgen ι r hmemF)
  have hP_dvd_L : P ∣ L := by
    obtain ⟨K, hK⟩ := greedyDigitAt_zpow_smul_eventually_shift hd1 hdsf hθd hFgen ι hr (L : ℤ)
    have hfix : (fundPosUnitPos hd1 hdsf hθd hFgen ι ^ (L : ℤ)) • r = r := by
      rw [zpow_natCast]; exact pow_card_shintaniCycle_smul hd1 hdsf hθd hFgen ι p r
    refine PisotExpansion.minimalBasePeriod_dvd
      ⟨card_shintaniCycleFinset_pos hd1 hdsf hθd hFgen ι p r, (-K).toNat, fun n hn ↦ ?_⟩
    dsimp only
    have h := hK (-n : ℤ) (by omega); rw [hfix] at h
    rw [show -((n + L : ℕ) : ℤ) = (-n : ℤ) - (L : ℤ) by omega]; exact h.symm
  exact Nat.dvd_antisymm hL_dvd_P hP_dvd_L

/-- For `2 ≤ p`, `shintaniInvP` does not lie in `ker(shintaniProj)`. -/
theorem shintaniInvP_notMem_ker {p : ℕ} [NeZero p] (hp2 : 2 ≤ p) :
    shintaniInvP hd1 hdsf hθd hFgen ι (NeZero.pos p) ∉
      LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p) := by
  intro hker
  obtain ⟨w, hw⟩ := (mem_ker_shintaniProj_iff hd1 hdsf hθd hFgen ι _).mp hker
  have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpw : (p : 𝓞 F) * w = 1 := RingOfIntegers.coe_injective (by
    rw [map_mul, map_natCast, hw, coe_shintaniInvP, mul_inv_cancel₀ hpF, map_one])
  have habs := absNorm_span_p hd1 hdsf hθd hFgen p
  rw [Ideal.span_singleton_eq_top.mpr (isUnit_iff_exists_inv.mpr ⟨w, hpw⟩),
    Ideal.absNorm_top] at habs
  nlinarith

/-- For `2 ≤ p`, the cycle length of `1 / p ∈ R_{F,p}` equals `invPBasePeriod p = ℓ_{F,p}`. -/
theorem card_cycle_shintaniInvP_eq_invPBasePeriod {p : ℕ} [NeZero p] (hp2 : 2 ≤ p) :
    (shintaniCycleFinset hd1 hdsf hθd hFgen ι p
      (shintaniInvP hd1 hdsf hθd hFgen ι (NeZero.pos p))).card =
      invPBasePeriod hd1 hdsf hθd hFgen ι p := by
  have hne : shintaniInvP hd1 hdsf hθd hFgen ι (NeZero.pos p) ≠ 0 := fun h0 ↦
    shintaniInvP_notMem_ker hd1 hdsf hθd hFgen ι hp2 (h0 ▸ Submodule.zero_mem _)
  rw [card_cycle_eq_minimalBasePeriod hd1 hdsf hθd hFgen ι hne, invPBasePeriod_def,
    coe_shintaniInvP, map_inv₀, map_natCast, one_div]

/-- **Lemma `orbit_length_is_cycle_length` (`|t| = 1`)**: when `|t| = 1`, every `r ∉ ker(π)` has
`minimalBasePeriod = |C_r| = invPBasePeriod = epsModOrder`. -/
theorem minimalBasePeriod_eq_epsModOrder_of_coordT_natAbs_eq_one {p : ℕ} [Fact p.Prime]
    (hp7 : 7 ≤ p) (hpinert : legendreSym p d = -1)
    (ht : (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs = 1)
    {r : shintaniSet F hd1 hdsf hθd hFgen ι p}
    (hr : r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)) :
    PisotExpansion.minimalBasePeriod (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))
        (ι (r : F)) = epsModOrder hd1 hdsf hθd hFgen ι p ∧
      invPBasePeriod hd1 hdsf hθd hFgen ι p = epsModOrder hd1 hdsf hθd hFgen ι p := by
  have hne : r ≠ 0 := fun h0 ↦ hr (h0 ▸ Submodule.zero_mem _)
  exact ⟨(card_cycle_eq_minimalBasePeriod hd1 hdsf hθd hFgen ι hne).symm.trans
      (card_cycle_eq_epsModOrder_of_coordT_natAbs_eq_one hd1 hdsf hθd hFgen ι hp7 hpinert ht hr),
    (card_cycle_shintaniInvP_eq_invPBasePeriod hd1 hdsf hθd hFgen ι (by omega : 2 ≤ p)).symm.trans
      (card_cycle_eq_epsModOrder_of_coordT_natAbs_eq_one hd1 hdsf hθd hFgen ι hp7 hpinert ht
        (shintaniInvP_notMem_ker hd1 hdsf hθd hFgen ι (by omega : 2 ≤ p)))⟩

/-- **Lemma `sum_of_a_cycle_is_l` (unconditional)**: for every `r ∈ R_{F,p}`,
`∑ r' ∈ C_r, (r₁' + r₂') = |C_r|`. -/
theorem sum_coords_shintaniCycle_eq_card (p : ℕ) [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    ∑ r' ∈ shintaniCycleFinset hd1 hdsf hθd hFgen ι p r,
      (shintaniCoord₁ r' + shintaniCoord₂ r') =
      ((shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card : ℚ) := by
  let L := (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card
  let g := fundPosUnitPos hd1 hdsf hθd hFgen ι
  have _ : NeZero L := ⟨(card_shintaniCycleFinset_pos hd1 hdsf hθd hFgen ι p r).ne'⟩
  let f : Fin L → shintaniSet F hd1 hdsf hθd hFgen ι p := fun i ↦ (g ^ (i : ℕ)) • r
  have hstep : ∀ i : Fin L, f (i + 1) = g • f i := fun i ↦ by
    dsimp [f]
    have hval : ((i + 1 : Fin L) : ℕ) = ((i : ℕ) + 1) % L := by
      change ((i : ℕ) + (1 % L)) % L = _; simp [Nat.add_mod]
    have hmod : ∀ n : ℕ, (g ^ (n % L)) • r = (g ^ n) • r := fun n ↦ by
      have hq : (g ^ (L * (n / L))) • r = r :=
        (pow_smul_eq_self_iff hd1 hdsf hθd hFgen ι p r _).mpr (dvd_mul_right L (n / L))
      calc (g ^ (n % L)) • r
          = (g ^ (n % L)) • ((g ^ (L * (n / L))) • r) := by rw [hq]
        _ = (g ^ (n % L + L * (n / L))) • r := by rw [← mul_smul, ← pow_add]
        _ = (g ^ n) • r := by rw [Nat.mod_add_div]
    rw [hval, hmod, pow_succ', mul_smul]
  have hsum_eq : ∑ r' ∈ shintaniCycleFinset hd1 hdsf hθd hFgen ι p r,
      (shintaniCoord₁ r' + shintaniCoord₂ r') =
      ∑ i : Fin L, (shintaniCoord₁ (f i) + shintaniCoord₂ (f i)) := by
    rw [← Finset.sum_attach (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r)]
    exact (Fintype.sum_equiv (shintaniCycleEquivFin hd1 hdsf hθd hFgen ι p r) _ _
      (fun _ ↦ rfl)).symm
  let e1 : Fin L ≃ Fin L :=
    ⟨(· + 1), (· - 1), fun i ↦ add_sub_cancel_right i 1, fun i ↦ sub_add_cancel i 1⟩
  have hshift : ∑ i : Fin L, shintaniCoord₁ (f i) = ∑ i : Fin L, (1 - shintaniCoord₂ (f i)) :=
    (Fintype.sum_equiv e1 (fun i ↦ 1 - shintaniCoord₂ (f i)) (fun i ↦ shintaniCoord₁ (f i))
      fun i ↦ by dsimp [e1]; rw [hstep i, shintaniCoord₁_fundPosUnitPos_smul]).symm
  rw [hsum_eq, Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib]; simp [L]

/-- Corollary of `sum_coords_shintaniCycle_eq_card` when `|C_r| = epsModOrder p`. -/
theorem sum_coords_shintaniCycle_eq_epsModOrder (p : ℕ) [NeZero p]
    {r : shintaniSet F hd1 hdsf hθd hFgen ι p}
    (hcard : (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card =
      epsModOrder hd1 hdsf hθd hFgen ι p) :
    ∑ r' ∈ shintaniCycleFinset hd1 hdsf hθd hFgen ι p r,
      (shintaniCoord₁ r' + shintaniCoord₂ r') = (epsModOrder hd1 hdsf hθd hFgen ι p : ℚ) := by
  rw [sum_coords_shintaniCycle_eq_card, hcard]

end CycleLengthsAndSums

/-! ### 5. Hecke character cycle-invariance and orthogonality (Section 4.3 preliminaries) -/

private lemma sum_monoidHom_units_eq_zero {G : Type*} [Group G] [Fintype G] {χ : G →* ℂˣ}
    (hχ : χ ≠ 1) : ∑ g : G, (χ g : ℂ) = 0 := by
  have hex : ∃ g₀ : G, χ g₀ ≠ 1 := by by_contra! hall; exact hχ (MonoidHom.ext hall)
  obtain ⟨g₀, hg₀⟩ := hex
  have hmul : (χ g₀ : ℂ) * ∑ g : G, (χ g : ℂ) = ∑ g : G, (χ g : ℂ) := by
    rw [Finset.mul_sum]
    calc ∑ g : G, (χ g₀ : ℂ) * (χ g : ℂ)
        = ∑ g : G, (χ (g₀ * g) : ℂ) :=
          Finset.sum_congr rfl fun g _ ↦ by rw [map_mul, Units.val_mul]
      _ = ∑ g : G, (χ g : ℂ) := Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ (fun _ ↦ rfl)
  exact (mul_eq_zero.mp (by linear_combination hmul : ((χ g₀ : ℂ) - 1) * _ = 0)).resolve_left
    (sub_ne_zero.mpr (Units.ext_iff.not.mp hg₀))

section HeckeOrthogonality

open TauCeti.GlobalNumberFields

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
  (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)

/-- **Section 4.3 (cycle-invariance)**: `heckeCharKF (z' 𝒪_F) = heckeCharKF (z 𝒪_F)` along each
Shintani cycle. -/
theorem heckeCharKF_span_posUnit_smul (ι : F →+* ℝ) {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hp3 : p % 4 = 3) (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) (u : posUnitsSubgroup F)
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) {z z' : 𝓞 F} (hz : (z : F) = (p : F) * (r : F))
    (hz' : (z' : F) = (p : F) * ((u • r : shintaniSet F hd1 hdsf hθd hFgen ι p) : F)) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK (Ideal.span {z'}) =
      heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK (Ideal.span {z}) := by
  obtain ⟨w, hw⟩ := mem_range_ringOfIntegers_of_mem_adjoin hd1 hdsf hθd hFgen ι
    (posUnit_smul_sub_mul_mem_adjoin hd1 hdsf hθd hFgen ι p u r)
  have hcong : z' - (u.1 : 𝓞 F) * z ∈ Ideal.span {(p : 𝓞 F)} :=
    Ideal.mem_span_singleton.mpr ⟨w, RingOfIntegers.coe_injective (by
      rw [map_sub, map_mul, map_mul, map_natCast, ← RingOfIntegers.coe_eq_algebraMap,
        ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap, hz', hz, hw]
      ring)⟩
  have hp_pos : NumberField.IsTotallyPositive (p : F) := by
    rw [isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι]
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos; simp [hpR]
  have hz'_pos : NumberField.IsTotallyPositive (z' : F) := by
    rw [hz']; exact hp_pos.mul (isTotallyPositive_shintaniSet hd1 hdsf hθd hFgen ι (u • r))
  have huz_pos : NumberField.IsTotallyPositive (((u.1 : 𝓞 F) * z : 𝓞 F) : F) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_mul, ← RingOfIntegers.coe_eq_algebraMap,
      ← RingOfIntegers.coe_eq_algebraMap, hz]
    exact (mem_posUnitsSubgroup.mp u.2).mul
      (hp_pos.mul (isTotallyPositive_shintaniSet hd1 hdsf hθd hFgen ι r))
  rw [heckeCharKF_span_eq_of_sub_mem_of_isTotallyPositive F K hd1 hdsf hθd hFgen hp7 hp3 hpinert
      hyK hFK hz'_pos huz_pos hcong,
    heckeCharKF_span_singleton_mul_unit F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK u.1 z]

/-- **Remark `trivial_cycles`**: `heckeCharKF` vanishes on `p r 𝒪_F` for every `r ∈ ker(π)`. -/
theorem heckeCharKF_span_eq_zero_of_mem_ker (ι : F →+* ℝ) {p : ℕ} [hp : Fact p.Prime]
    (hp7 : 7 ≤ p) (hp3 : p % 4 = 3) (hpinert : legendreSym p d = -1) {yK : K}
    (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤)
    {r : shintaniSet F hd1 hdsf hθd hFgen ι p}
    (hr : r ∈ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)) {z : 𝓞 F}
    (hz : (z : F) = (p : F) * (r : F)) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK (Ideal.span {z}) = 0 := by
  obtain ⟨w, hw⟩ := (mem_ker_shintaniProj_iff hd1 hdsf hθd hFgen ι r).mp hr
  have hzw : z = (p : 𝓞 F) * w := RingOfIntegers.coe_injective (by
    rw [map_mul, map_natCast, hw, ← RingOfIntegers.coe_eq_algebraMap, hz])
  rw [hzw, ← Ideal.span_singleton_mul_span_singleton, map_mul,
    heckeCharKF_apply_span_p F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK, zero_mul]

private lemma finiteResidueChar_ne_one {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    let ψ := primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
    ψ.character.comp ((residueSignRayClass ψ.conductor).comp
      (MonoidHom.inl (𝓞 F ⧸ ψ.conductor.finitePart)ˣ (ψ.conductor.infinitePart → ℤˣ))) ≠ 1 := by
  intro ψ htriv
  let 𝔪 := ψ.conductor
  have hfin : 𝔪.finitePart = Ideal.span {(p : 𝓞 F)} := by
    dsimp only [𝔪, ψ]; rw [conductor_primArtinCharKF]
    exact abelianConductor_finitePart_eq F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
  let 𝔫 : Modulus F := ⟨⊤, top_ne_bot, 𝔪.infinitePart⟩
  have hdiv : 𝔫 ∣ 𝔪 := Modulus.dvd_iff.mpr ⟨by simp [𝔫], Finset.Subset.rfl⟩
  have hne : 𝔫 ≠ 𝔪 := fun heq ↦ (isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert).ne_top
    (hfin.symm.trans (congrArg Modulus.finitePart heq.symm))
  have hker : (classMap hdiv).ker ≤ ψ.character.ker := by
    intro c hc; rw [MonoidHom.mem_ker] at hc ⊢
    have hcl : rayClassToClassGroup 𝔪 c = 1 := by
      rw [rayClassToClassGroup_eq_oneEquivClassGroup_comp_classMap, MonoidHom.comp_apply,
        ← classMap_classMap (Modulus.one_dvd 𝔫) hdiv c, hc, map_one, map_one]
    obtain ⟨⟨u, s⟩, rfl⟩ := (range_residueSignRayClass 𝔪).ge hcl
    have hmap : residueSignRayClass 𝔫 (finiteUnitsMap (Modulus.dvd_iff.mp hdiv).1 u, s) = 1 := by
      simpa [classMap_residueSignRayClass] using hc
    obtain ⟨ε, hε⟩ := (ker_residueSignRayClass 𝔫).le hmap
    have hs_eq : (unitsResidueSignHom 𝔪 ε).2 = s := funext fun w ↦ by
      have hεw := congrFun (congrArg Prod.snd hε) w
      simpa only [unitsResidueSignHom_apply, residueSignHom_snd, modulusSignHom_apply,
        coe_unitsToPrimeToSubgroup] using hεw
    let v := (unitsResidueSignHom 𝔪 ε).1
    have hvs : residueSignRayClass 𝔪 (v, s) = 1 := by
      rw [show (v, s) = unitsResidueSignHom 𝔪 ε from Prod.ext rfl hs_eq.symm]
      exact (ker_residueSignRayClass 𝔪).ge ⟨ε, rfl⟩
    have hfactor : residueSignRayClass 𝔪 (u, s) = residueSignRayClass 𝔪 (u * v⁻¹, 1) := by
      rw [← mul_one (residueSignRayClass 𝔪 (u, s)), ← inv_one, ← hvs, ← map_inv, ← map_mul]; simp
    rw [hfactor]
    exact DFunLike.congr_fun htriv (u * v⁻¹)
  let eQ := QuotientGroup.quotientKerEquivOfSurjective (classMap hdiv) (classMap_surjective hdiv)
  let φ : RayClassCharacter 𝔫 :=
    (QuotientGroup.lift (classMap hdiv).ker ψ.character hker).comp eQ.symm.toMonoidHom
  have hind : φ.induced hdiv = ψ.character := MonoidHom.ext fun c ↦ by
    rw [RayClassCharacter.induced_apply]
    change QuotientGroup.lift _ ψ.character hker (eQ.symm (classMap hdiv c)) = _
    have hsymm : eQ.symm (classMap hdiv c) = QuotientGroup.mk c := eQ.symm_apply_eq.mpr rfl
    rw [hsymm, QuotientGroup.lift_mk]
  exact hne ((RayClassCharacter.isPrimitive_iff _).mp ψ.isPrimitive 𝔫 hdiv φ hind)

private lemma heckeCharKF_span_eq_finiteResidueChar {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hp3 : p % 4 = 3) (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) {z : 𝓞 F}
    (hz_pos : NumberField.IsTotallyPositive (z : F)) (hzp : z ∉ Ideal.span {(p : 𝓞 F)})
    (u : (𝓞 F ⧸
      (primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK).conductor.finitePart)ˣ)
    (hu : (u : 𝓞 F ⧸ (primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos
        hyK hFK).conductor.finitePart) = Ideal.Quotient.mk _ z) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK (Ideal.span {z}) =
      ((primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK).character
        (residueSignRayClass _ (u, 1)) : ℂ) := by
  let ψ := primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  have hfin : ψ.conductor.finitePart = Ideal.span {(p : 𝓞 F)} := by
    dsimp only [ψ]; rw [conductor_primArtinCharKF]
    exact abelianConductor_finitePart_eq F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
  have hp_max := isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert
  have hgood : Ideal.IsPrimeTo (Ideal.span {z}) ψ.conductor.support := by
    rw [Ideal.isPrimeTo_iff]
    refine ⟨?_, fun v hv hvdvd ↦ ?_⟩
    · rw [ne_eq, Ideal.span_singleton_eq_bot]
      intro h0; exact hzp (by rw [h0]; exact Ideal.zero_mem _)
    · have hv_eq : v.asIdeal = Ideal.span {(p : 𝓞 F)} := by
        have hdvd := (Modulus.mem_support_iff _ v).mp hv; rw [hfin] at hdvd
        exact (hp_max.eq_of_le v.isMaximal.ne_top (Ideal.le_of_dvd hdvd)).symm
      exact hzp (hv_eq ▸ Ideal.dvd_span_singleton.mp hvdvd)
  let Iz : integralIdealsPrimeTo ψ.conductor :=
    ⟨Ideal.span {z}, Modulus.mem_integralIdealsPrimeTo.mpr
      ((Modulus.isCoprimeTo_iff).mpr (Ideal.isPrimeTo_iff.mp hgood))⟩
  obtain ⟨xz, hxz_val, hz_class⟩ := exists_idealClass_eq_principalRayClass (J := Iz) rfl
  have hres : residueSignHom ψ.conductor xz = (u, 1) := Prod.ext (Units.ext (by
    rw [residueSignHom_fst, coe_residueHom, hu]
    exact residue_eq xz (a := z) (b := 1) (by simp)
      (by rw [map_one, one_mul, hxz_val, RingOfIntegers.coe_eq_algebraMap])))
    (by rw [residueSignHom_snd, modulusSignHom_eq_one_iff]
        exact fun w _ ↦ hxz_val.symm ▸ NumberField.isTotallyPositive_iff.mp hz_pos w.1 w.2)
  rw [heckeCharKF_def, RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hgood]
  congr 1; change ψ.character.onIdeals Iz = _
  rw [RayClassCharacter.onIdeals_apply, hz_class, ← residueSignRayClass_residueSignHom, hres]

/-- **Section 4.3 (character orthogonality over `shintaniSet`)**: summing `heckeCharKF (p r 𝒪_F)`
over all `r ∈ R_{F,p}` yields `0`. -/
theorem sum_heckeCharKF_shintaniSet_eq_zero (ι : F →+* ℝ) {p : ℕ} [hp : Fact p.Prime]
    (hp7 : 7 ≤ p) (hp3 : p % 4 = 3) (hpinert : legendreSym p d = -1) {yK : K}
    (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤)
    (mulP : shintaniSet F hd1 hdsf hθd hFgen ι p → 𝓞 F)
    (hmulP : ∀ r, (mulP r : F) = (p : F) * (r : F)) :
    ∑ r : shintaniSet F hd1 hdsf hθd hFgen ι p,
      heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK (Ideal.span {mulP r}) = 0 := by
  classical
  have _ : (Ideal.span {(p : 𝓞 F)}).IsMaximal := isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert
  let _ : Field (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := Ideal.Quotient.field (Ideal.span {(p : 𝓞 F)})
  have _ : Finite (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := finite_quotient_span_p hd1 hdsf hθd hFgen p
  let _ : Fintype (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := Fintype.ofFinite _
  let ψ := primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  have hfin : ψ.conductor.finitePart = Ideal.span {(p : 𝓞 F)} := by
    dsimp only [ψ]; rw [conductor_primArtinCharKF]
    exact abelianConductor_finitePart_eq F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
  let eQ : (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) ≃+* (𝓞 F ⧸ ψ.conductor.finitePart) :=
    Ideal.quotEquivOfEq hfin.symm
  let eU : (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)})ˣ ≃* (𝓞 F ⧸ ψ.conductor.finitePart)ˣ :=
    Units.mapEquiv eQ.toMulEquiv
  let _ : Fintype (𝓞 F ⧸ ψ.conductor.finitePart)ˣ := Fintype.ofEquiv _ eU.toEquiv
  let χfin : (𝓞 F ⧸ ψ.conductor.finitePart)ˣ →* ℂˣ :=
    ψ.character.comp ((residueSignRayClass ψ.conductor).comp
      (MonoidHom.inl (𝓞 F ⧸ ψ.conductor.finitePart)ˣ (ψ.conductor.infinitePart → ℤˣ)))
  have hp_pos : NumberField.IsTotallyPositive (p : F) := by
    rw [isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι]
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos; simp [hpR]
  let c : ℕ := Fintype.card (LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p))
  have hfiber_card : ∀ q : 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)},
      (Finset.univ.filter (fun r : shintaniSet F hd1 hdsf hθd hFgen ι p ↦
        shintaniProj hd1 hdsf hθd hFgen ι p r = q)).card = c := fun q ↦ by
    obtain ⟨r₀, hr₀⟩ := surjective_shintaniProj hd1 hdsf hθd hFgen ι p q
    let eF : LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p) ≃
        ↥(Finset.univ.filter (fun r : shintaniSet F hd1 hdsf hθd hFgen ι p ↦
          shintaniProj hd1 hdsf hθd hFgen ι p r = q)) :=
      { toFun := fun x ↦ ⟨r₀ + x.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [map_add, hr₀, LinearMap.mem_ker.mp x.2, add_zero]⟩⟩
        invFun := fun r ↦ ⟨r.1 - r₀, by
          rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp r.2).2, hr₀, sub_self]⟩
        left_inv := fun x ↦ Subtype.ext (by simp)
        right_inv := fun r ↦ Subtype.ext (by simp) }
    rw [← Fintype.card_coe]; exact (Fintype.card_congr eF).symm
  rw [← Finset.sum_fiberwise Finset.univ (shintaniProj hd1 hdsf hθd hFgen ι p)]
  have hterm : ∀ q : 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)},
      ∑ r ∈ Finset.univ.filter (fun r ↦ shintaniProj hd1 hdsf hθd hFgen ι p r = q),
        heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK (Ideal.span {mulP r}) =
      if hq : q = 0 then 0 else (c : ℂ) * (χfin (eU (Units.mk0 q hq)) : ℂ) := fun q ↦ by
    split_ifs with hq
    · subst hq
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      exact heckeCharKF_span_eq_zero_of_mem_ker F K hd1 hdsf hθd hFgen ι hp7 hp3 hpinert hyK hFK
        (LinearMap.mem_ker.mpr (Finset.mem_filter.mp hr).2) (hmulP r)
    · have hval : ∀ r ∈ Finset.univ.filter (fun r ↦ shintaniProj hd1 hdsf hθd hFgen ι p r = q),
          heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK (Ideal.span {mulP r}) =
            (χfin (eU (Units.mk0 q hq)) : ℂ) := fun r hr ↦ by
        have hmk : Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)}) (mulP r) = q := by
          rw [← shintaniProj_apply hd1 hdsf hθd hFgen ι r (hmulP r), (Finset.mem_filter.mp hr).2]
        have hzp : mulP r ∉ Ideal.span {(p : 𝓞 F)} := fun hmem ↦
          hq (hmk.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hmem))
        have hz_pos : NumberField.IsTotallyPositive (mulP r : F) := by
          rw [hmulP r]; exact hp_pos.mul (isTotallyPositive_shintaniSet hd1 hdsf hθd hFgen ι r)
        have hu : ((eU (Units.mk0 q hq) : (𝓞 F ⧸ ψ.conductor.finitePart)ˣ) :
            𝓞 F ⧸ ψ.conductor.finitePart) = Ideal.Quotient.mk _ (mulP r) := by
          change eQ q = Ideal.Quotient.mk _ (mulP r); rw [← hmk]; rfl
        exact heckeCharKF_span_eq_finiteResidueChar F K hd1 hdsf hθd hFgen hp7 hp3 hpinert
          hyK hFK hz_pos hzp (eU (Units.mk0 q hq)) hu
      rw [Finset.sum_congr rfl hval, Finset.sum_const, hfiber_card q, nsmul_eq_mul]
  simp_rw [hterm]
  have hfilt : (∑ q : 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)},
      if hq : q = 0 then (0 : ℂ) else (c : ℂ) * (χfin (eU (Units.mk0 q hq)) : ℂ)) =
      ∑ q ∈ Finset.univ.filter (fun q : 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)} ↦ q ≠ 0),
        (if hq : q = 0 then (0 : ℂ) else (c : ℂ) * (χfin (eU (Units.mk0 q hq)) : ℂ)) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq ↦ by
      have hq0 : q = 0 := by simpa using hq
      simp [hq0]).symm
  have hsum_units : ∑ q ∈ Finset.univ.filter (fun q : 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)} ↦ q ≠ 0),
      (if hq : q = 0 then (0 : ℂ) else (c : ℂ) * (χfin (eU (Units.mk0 q hq)) : ℂ)) =
      (c : ℂ) * ∑ u : (𝓞 F ⧸ ψ.conductor.finitePart)ˣ, (χfin u : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun q hq ↦ eU (Units.mk0 q (Finset.mem_filter.mp hq).2))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ by simpa using Units.ext_iff.mp (eU.injective heq))
      (fun u _ ↦ ⟨(eU.symm u : 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eU.symm u).ne_zero⟩, by simp [Units.mk0]⟩)
      (fun q hq ↦ by have hq0 : q ≠ 0 := (Finset.mem_filter.mp hq).2; simp [hq0])
  rw [hfilt, hsum_units, sum_monoidHom_units_eq_zero
    (finiteResidueChar_ne_one F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK), mul_zero]

end HeckeOrthogonality

end Papers.arxiv_2309_04066
