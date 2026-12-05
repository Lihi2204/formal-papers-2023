module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchen Zhao, Dong E. Liu, "Extracting
   Error Thresholds through the Framework of Approximate Quantum Error Correction Condition",
   arXiv:2312.16991 (v1), https://arxiv.org/abs/2312.16991, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.043258. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16991/README.md.
-/

public import Papers.arxiv_2312_16991.ToricLowNoiseWeights

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Toric Code Defect Lower Bound, `e^{-4β}` Asymptotics, and Factor-8 Discrepancy

Formalizes the low-noise `e^{-4β} → 0⁺` asymptotic excess of the 2D toric code Rényi AQEC
relative entropy above its zero-temperature RBIM limit and documents the factor-8 discrepancy
between Main Text Eq. (15) and SI Eq. (S102):

1. Total coboundary defect sum `toricReplicaDefectSum`, the dichotomy `0` or `≥ 4`
   (`toricReplicaDefectSum_eq_zero_or_four_le`), and exact value `4` on single-flip
   configurations.
2. Zero-temperature RBIM normalized partition polynomials (`toricRBIMNormZ`, `toricRBIMNormZMatch`)
   and the leading `e^{-4β}` asymptotic coefficient `toricFirstOrderBetaCoeff`
   (`tendsto_exp_mul_renyi_sub_rbim_atTop`, SI Eqs. S102–S103).
3. Small-noise `u = e^{-2h} → 0⁺` limit `8 L R / (R - 1)` of `toricFirstOrderBetaCoeff L R u / u`,
   thermodynamic `L → ∞` divergence (SI Eqs. S102, S104), and the exact factor-8 discrepancy
   witness `main_eq_15_vs_si_eq_S102_discrepancy` against Main Text Eq. (15).

All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Main Text Eq. (15) and
Supplemental Information Sec. SIII, Eqs. (S101)–(S104).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_16991

/-! ### Coboundary Defect Lower Bound, `e^{-4β}` Asymptotics, and Factor-8 Discrepancy -/

private lemma fin_add_one_ne_self {R : ℕ} [NeZero R] (hR : 2 ≤ R) (α : Fin R) : α + 1 ≠ α := by
  intro h
  have h1 : (1 : Fin R) = 0 := add_left_cancel (h.trans (add_zero α).symm)
  rcases R with _ | _ | k
  · omega
  · omega
  · have hv := congrArg Fin.val h1
    simp at hv

private lemma fin_sub_one_ne_self {R : ℕ} [NeZero R] (hR : 2 ≤ R) (α : Fin R) : α - 1 ≠ α :=
  fun h ↦ fin_add_one_ne_self hR (α - 1) (by rw [sub_add_cancel, h])

private lemma cOfSpin_toricGroundConfig_local (L R : ℕ) [NeZero L] (α : Fin R) :
    cOfSpin (toricGroundConfig L R α) = ∅ := by
  ext e
  rw [mem_cOfSpin_iff, toricGroundConfig_apply]
  simp

private lemma cOfSpin_toricSingleFlipConfig_local {L R : ℕ} [NeZero L] (α₀ : Fin R)
    (e₀ : ToricEdge L) (α : Fin R) :
    cOfSpin (toricSingleFlipConfig α₀ e₀ α) = if α = α₀ then {e₀} else ∅ := by
  ext e
  rw [mem_cOfSpin_iff, toricSingleFlipConfig_apply]
  by_cases hα : α = α₀ <;> by_cases he : e = e₀ <;> simp [hα, he]

private lemma inv_cosh_le_two_exp_neg (β : ℝ) : (Real.cosh β)⁻¹ ≤ 2 * Real.exp (-β) := by
  have hge : Real.exp β / 2 ≤ Real.cosh β := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-β)]
  rw [Real.exp_neg]
  calc (Real.cosh β)⁻¹ ≤ (Real.exp β / 2)⁻¹ := inv_anti₀ (by positivity) hge
    _ = 2 * (Real.exp β)⁻¹ := by rw [inv_div, div_eq_mul_inv, mul_comm]

private lemma tendsto_inv_cosh_atTop_local :
    Filter.Tendsto (fun β : ℝ ↦ (Real.cosh β)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2)
    (fun β ↦ inv_nonneg.mpr (Real.cosh_pos β).le) inv_cosh_le_two_exp_neg

private lemma tendsto_sum_finset_real_local {ι α : Type*} (s : Finset ι)
    (l : Filter α) (f : ι → α → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun u ↦ ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Total plaquette defect count `∑ α, |∂*(c*(η α) ∆ c*(η (α+1)))|` across all replica bonds. -/
def toricReplicaDefectSum (L R : ℕ) [NeZero L] [NeZero R] (η : Fin R → ToricConfig L) : ℕ :=
  ∑ α : Fin R, (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card

/-- Definitional expansion of `toricReplicaDefectSum`. -/
theorem toricReplicaDefectSum_def (L R : ℕ) [NeZero L] [NeZero R]
    (η : Fin R → ToricConfig L) :
    toricReplicaDefectSum L R η =
      ∑ α : Fin R, (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card := by rfl

private lemma fin_ofNat_add_one {R : ℕ} [NeZero R] (k : ℕ) :
    Fin.ofNat R (k + 1) = Fin.ofNat R k + 1 :=
  Fin.ext (by
    rw [Fin.val_add, show (1 : Fin R) = Fin.ofNat R 1 from rfl,
      Fin.val_ofNat, Fin.val_ofNat, Fin.val_ofNat, ← Nat.add_mod])

private lemma fin_eq_add_nat {R : ℕ} [NeZero R] (α : Fin R) (k : ℕ) :
    ∀ _hlt : k ≤ R, (α + Fin.ofNat R k = α ↔ k = 0 ∨ k = R) := by
  intro hlt
  have hR_pos : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  have hval : (α + Fin.ofNat R k = α) ↔ Fin.ofNat R k = 0 := by
    constructor
    · intro h; exact add_left_cancel (h.trans (add_zero α).symm)
    · intro h; rw [h, add_zero]
  rw [hval, Fin.ext_iff, Fin.val_zero, Fin.val_ofNat]
  constructor
  · intro hmod
    rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q, hq⟩
    rcases q with _ | _ | m
    · left; omega
    · right; omega
    · exfalso; nlinarith
  · rintro (rfl | rfl) <;> simp

private lemma coboundary_eq_next_of_all_ne {L R : ℕ} [NeZero L] [NeZero R] (hR : 2 ≤ R)
    (η : Fin R → ToricConfig L) (α₀ : Fin R)
    (hzero : ∀ α : Fin R, α ≠ α₀ →
      coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1)))) :
    coboundary (cOfSpin (η α₀)) = coboundary (cOfSpin (η (α₀ + 1))) := by
  have hcb_eq : ∀ k : ℕ, k ≤ R - 1 →
      coboundary (cOfSpin (η (α₀ + 1))) =
        coboundary (cOfSpin (η ((α₀ + 1) + Fin.ofNat R k))) := fun k hk ↦ by
    induction k with
    | zero => rw [show Fin.ofNat R 0 = 0 from rfl, add_zero]
    | succ m ih =>
      have hne_m : (α₀ + 1) + Fin.ofNat R m ≠ α₀ := by
        intro heq
        have heq' : α₀ + Fin.ofNat R (m + 1) = α₀ := by
          rw [fin_ofNat_add_one, add_comm (Fin.ofNat R m) 1, ← add_assoc, heq]
        have hmod := (fin_eq_add_nat α₀ (m + 1) (by omega)).mp heq'
        omega
      rw [fin_ofNat_add_one, ← add_assoc]
      exact (ih (by omega)).trans (hzero _ hne_m)
  have hfin := hcb_eq (R - 1) le_rfl
  have hwrap : (α₀ + 1) + Fin.ofNat R (R - 1) = α₀ := by
    calc (α₀ + 1) + Fin.ofNat R (R - 1)
        = α₀ + (1 + Fin.ofNat R (R - 1)) := add_assoc _ _ _
      _ = α₀ + (Fin.ofNat R (R - 1) + 1) := by rw [add_comm 1 _]
      _ = α₀ + Fin.ofNat R ((R - 1) + 1) := by rw [← fin_ofNat_add_one]
      _ = α₀ + Fin.ofNat R R := by rw [show (R - 1) + 1 = R by omega]
      _ = α₀ := by
        rw [show Fin.ofNat R R = 0 from
          Fin.ext (by rw [Fin.val_ofNat, Fin.val_zero, Nat.mod_self]), add_zero]
  rw [hwrap] at hfin
  exact hfin.symm

/-- Every replica configuration either has identical plaquette syndromes across all replicas
(the RBIM sector) or has total coboundary defect count `≥ 4` for `2 ≤ L, 2 ≤ R` (SI Eq. S102). -/
theorem toricReplicaDefectSum_eq_zero_or_four_le (L R : ℕ) [NeZero L] [NeZero R] (hL : 2 ≤ L)
    (hR : 2 ≤ R) (η : Fin R → ToricConfig L) :
    (∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p) ∨
      4 ≤ toricReplicaDefectSum L R η := by
  by_cases hsy :
      ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
  · exact Or.inl hsy
  · right
    push Not at hsy
    obtain ⟨α₀, p₀, hp₀⟩ := hsy
    have hd_pos : 0 < (coboundary (symmDiff (cOfSpin (η α₀)) (cOfSpin (η (α₀ + 1))))).card := by
      rw [Finset.card_pos, Finset.nonempty_iff_ne_empty, ne_eq,
        coboundary_symmDiff_eq_empty_iff, coboundary_cOfSpin_eq_iff]
      exact fun hall ↦ hp₀ (hall p₀)
    have hex2 : ∃ α₁ : Fin R, α₁ ≠ α₀ ∧
        0 < (coboundary (symmDiff (cOfSpin (η α₁)) (cOfSpin (η (α₁ + 1))))).card := by
      by_contra hnone
      push Not at hnone
      have hcb := coboundary_eq_next_of_all_ne hR η α₀ fun α hne ↦
        (coboundary_symmDiff_eq_empty_iff _ _).mp
          (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hnone α hne)))
      have h0 : (coboundary (symmDiff (cOfSpin (η α₀)) (cOfSpin (η (α₀ + 1))))).card = 0 := by
        rw [(coboundary_symmDiff_eq_empty_iff _ _).mpr hcb, Finset.card_empty]
      omega
    obtain ⟨α₁, hne, hd₁_pos⟩ := hex2
    obtain ⟨m₀, hm₀⟩ := even_card_coboundary hL (symmDiff (cOfSpin (η α₀)) (cOfSpin (η (α₀ + 1))))
    obtain ⟨m₁, hm₁⟩ := even_card_coboundary hL (symmDiff (cOfSpin (η α₁)) (cOfSpin (η (α₁ + 1))))
    have hd0_ge2 : 2 ≤ (coboundary (symmDiff (cOfSpin (η α₀)) (cOfSpin (η (α₀ + 1))))).card := by
      omega
    have hd1_ge2 : 2 ≤ (coboundary (symmDiff (cOfSpin (η α₁)) (cOfSpin (η (α₁ + 1))))).card := by
      omega
    have hpair : (coboundary (symmDiff (cOfSpin (η α₀)) (cOfSpin (η (α₀ + 1))))).card +
        (coboundary (symmDiff (cOfSpin (η α₁)) (cOfSpin (η (α₁ + 1))))).card ≤
        toricReplicaDefectSum L R η := by
      rw [toricReplicaDefectSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ α₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ α₁⟩)]
      omega
    omega

/-- `toricReplicaDefectSum` vanishes on `toricGroundConfig`. -/
@[simp]
theorem toricReplicaDefectSum_toricGroundConfig (L R : ℕ) [NeZero L] [NeZero R] :
    toricReplicaDefectSum L R (toricGroundConfig L R) = 0 := by
  rw [toricReplicaDefectSum_def]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [cOfSpin_toricGroundConfig_local, cOfSpin_toricGroundConfig_local, symmDiff_self,
    Finset.bot_eq_empty, coboundary_empty, Finset.card_empty]

/-- Exact coboundary defect sum `4` on every `toricSingleFlipConfig` for `2 ≤ L, 2 ≤ R`. -/
theorem toricReplicaDefectSum_toricSingleFlipConfig (L R : ℕ) [NeZero L] [NeZero R]
    (hL : 2 ≤ L) (hR : 2 ≤ R) (α₀ : Fin R) (e₀ : ToricEdge L) :
    toricReplicaDefectSum L R (toricSingleFlipConfig α₀ e₀) = 4 := by
  have hα_ne : α₀ - 1 ≠ α₀ := fin_sub_one_ne_self hR α₀
  have hα_ne' : α₀ ≠ α₀ + 1 := (fin_add_one_ne_self hR α₀).symm
  rw [toricReplicaDefectSum_def]
  have hcard : ∀ α : Fin R,
      (coboundary (symmDiff (cOfSpin (toricSingleFlipConfig α₀ e₀ α))
        (cOfSpin (toricSingleFlipConfig α₀ e₀ (α + 1))))).card =
      if α = α₀ ∨ α = α₀ - 1 then 2 else 0 := fun α ↦ by
    have ha1 : α + 1 = α₀ ↔ α = α₀ - 1 := eq_sub_iff_add_eq.symm
    by_cases h1 : α = α₀
    · subst h1
      have hne : α + 1 ≠ α := hα_ne'.symm
      rw [cOfSpin_toricSingleFlipConfig_local, ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim,
        cOfSpin_toricSingleFlipConfig_local, ite_eq_right_iff.mpr fun hy ↦ (hne hy).elim,
        ← Finset.bot_eq_empty, symmDiff_bot, coboundary_singleton_card hL e₀,
        ite_eq_left_iff.mpr fun hn ↦ (hn (Or.inl rfl)).elim]
    · by_cases h2 : α = α₀ - 1
      · have h2' : α + 1 = α₀ := ha1.mpr h2
        rw [cOfSpin_toricSingleFlipConfig_local, ite_eq_right_iff.mpr fun hy ↦ (h1 hy).elim,
          cOfSpin_toricSingleFlipConfig_local, ite_eq_left_iff.mpr fun hn ↦ (hn h2').elim,
          ← Finset.bot_eq_empty, bot_symmDiff, coboundary_singleton_card hL e₀,
          ite_eq_left_iff.mpr fun hn ↦ (hn (Or.inr h2)).elim]
      · have h2' : α + 1 ≠ α₀ := fun hc ↦ h2 (ha1.mp hc)
        rw [cOfSpin_toricSingleFlipConfig_local, ite_eq_right_iff.mpr fun hy ↦ (h1 hy).elim,
          cOfSpin_toricSingleFlipConfig_local, ite_eq_right_iff.mpr fun hy ↦ (h2' hy).elim,
          symmDiff_self, Finset.bot_eq_empty, coboundary_empty, Finset.card_empty,
          ite_eq_right_iff.mpr fun hy ↦ (not_or.mpr ⟨h1, h2⟩ hy).elim]
  simp_rw [hcard]
  have hsplit : (∑ α : Fin R, if α = α₀ ∨ α = α₀ - 1 then 2 else 0) =
      ∑ _ ∈ ({α₀, α₀ - 1} : Finset (Fin R)), 2 := by
    rw [← Finset.sum_filter]
    congr 1; ext α; simp
  rw [hsplit, Finset.sum_const, Finset.card_pair hα_ne.symm]
  norm_num

/-- Ground-normalized zero-temperature RBIM partition function in `u = e^{-2h}`. -/
def toricRBIMNormZ (L R : ℕ) [NeZero L] [NeZero R] (u : ℝ) : ℝ :=
  ∑ η : Fin R → ToricConfig L,
    if ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
    then u ^ toricTotalFlipCount η else 0

/-- Ground-normalized zero-temperature RBIM logical-matching partition function in `u = e^{-2h}`. -/
def toricRBIMNormZMatch (L R : ℕ) [NeZero L] [NeZero R] (u : ℝ) : ℝ :=
  ∑ η : Fin R → ToricConfig L,
    (if ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
    then u ^ toricTotalFlipCount η else 0) * toricLogicalMatchFactor L R η

/-- Definitional expansion of `toricRBIMNormZ`. -/
theorem toricRBIMNormZ_def (L R : ℕ) [NeZero L] [NeZero R] (u : ℝ) :
    toricRBIMNormZ L R u =
      ∑ η : Fin R → ToricConfig L,
        if ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
        then u ^ toricTotalFlipCount η else 0 := by rfl

/-- Definitional expansion of `toricRBIMNormZMatch`. -/
theorem toricRBIMNormZMatch_def (L R : ℕ) [NeZero L] [NeZero R] (u : ℝ) :
    toricRBIMNormZMatch L R u =
      ∑ η : Fin R → ToricConfig L,
        (if ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
        then u ^ toricTotalFlipCount η else 0) * toricLogicalMatchFactor L R η := by rfl

/-- Zero-temperature RBIM Rényi AQEC relative entropy `S^(R)_RBIM(L, R, p)`. -/
def toricRBIMRenyiRelEnt (L R : ℕ) [NeZero L] [NeZero R] (p : ℝ) : ℝ :=
  (1 - (R : ℝ))⁻¹ *
    Real.log (toricRBIMSameLogicalPartition L R (toricReplicaField p) /
      toricRBIMPartition L R (toricReplicaField p))

/-- Definitional expansion of `toricRBIMRenyiRelEnt`. -/
theorem toricRBIMRenyiRelEnt_def (L R : ℕ) [NeZero L] [NeZero R] (p : ℝ) :
    toricRBIMRenyiRelEnt L R p =
      (1 - (R : ℝ))⁻¹ *
        Real.log (toricRBIMSameLogicalPartition L R (toricReplicaField p) /
          toricRBIMPartition L R (toricReplicaField p)) := by rfl

/-- Leading `e^{-4β}` asymptotic coefficient of `S^(R)(β, p(u)) - S^(R)_RBIM(p(u))`
(SI Eqs. S102–S103). -/
def toricFirstOrderBetaCoeff (L R : ℕ) [NeZero L] [NeZero R] (u : ℝ) : ℝ :=
  (1 - (R : ℝ))⁻¹ *
    ((4 * ∑ η : Fin R → ToricConfig L,
        if toricReplicaDefectSum L R η = 4
        then u ^ toricTotalFlipCount η * toricLogicalMatchFactor L R η else 0) /
      toricRBIMNormZMatch L R u -
    (4 * ∑ η : Fin R → ToricConfig L,
        if toricReplicaDefectSum L R η = 4 then u ^ toricTotalFlipCount η else 0) /
      toricRBIMNormZ L R u)

/-- Definitional expansion of `toricFirstOrderBetaCoeff`. -/
theorem toricFirstOrderBetaCoeff_def (L R : ℕ) [NeZero L] [NeZero R] (u : ℝ) :
    toricFirstOrderBetaCoeff L R u =
      (1 - (R : ℝ))⁻¹ *
        ((4 * ∑ η : Fin R → ToricConfig L,
            if toricReplicaDefectSum L R η = 4
            then u ^ toricTotalFlipCount η * toricLogicalMatchFactor L R η else 0) /
          toricRBIMNormZMatch L R u -
        (4 * ∑ η : Fin R → ToricConfig L,
            if toricReplicaDefectSum L R η = 4 then u ^ toricTotalFlipCount η else 0) /
          toricRBIMNormZ L R u) := by rfl

private lemma plaquetteSpin_toricGroundConfig_sync (L R : ℕ) [NeZero R] :
    ∀ α : Fin R, ∀ p : ToricSite L,
      plaquetteSpin (toricGroundConfig L R α) p =
        plaquetteSpin (toricGroundConfig L R (α + 1)) p := fun α p ↦ by
  have hg : ∀ β : Fin R, toricGroundConfig L R β = fun _ ↦ true :=
    fun β ↦ funext fun e ↦ toricGroundConfig_apply L R β e
  rw [hg α, hg (α + 1)]

private lemma toricRBIMNormZ_pos (L R : ℕ) [NeZero L] [NeZero R] {u : ℝ} (hu : 0 ≤ u) :
    0 < toricRBIMNormZ L R u := by
  rw [toricRBIMNormZ_def]
  refine Finset.sum_pos' (fun η _ ↦ by
      split_ifs <;> [exact pow_nonneg hu _; exact le_rfl])
    ⟨toricGroundConfig L R, Finset.mem_univ _, by
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn (plaquetteSpin_toricGroundConfig_sync L R)).elim,
        toricTotalFlipCount_toricGroundConfig, pow_zero]
      norm_num⟩

private lemma toricRBIMNormZMatch_pos (L R : ℕ) [NeZero L] [NeZero R] {u : ℝ} (hu : 0 ≤ u) :
    0 < toricRBIMNormZMatch L R u := by
  rw [toricRBIMNormZMatch_def]
  refine Finset.sum_pos' (fun η _ ↦ mul_nonneg
      (by split_ifs <;> [exact pow_nonneg hu _; exact le_rfl])
      (toricLogicalMatchFactor_nonneg L R η))
    ⟨toricGroundConfig L R, Finset.mem_univ _, by
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn (plaquetteSpin_toricGroundConfig_sync L R)).elim,
        toricTotalFlipCount_toricGroundConfig, pow_zero,
        toricLogicalMatchFactor_toricGroundConfig, mul_one]
      norm_num⟩

private lemma toricRBIMRenyiRelEnt_eq_normZ (L R : ℕ) [NeZero L] [NeZero R] {u : ℝ}
    (hu : 0 < u) :
    toricRBIMRenyiRelEnt L R (u / (1 + u)) =
      (1 - (R : ℝ))⁻¹ * Real.log (toricRBIMNormZMatch L R u / toricRBIMNormZ L R u) := by
  rw [toricRBIMRenyiRelEnt_def, toricRBIMSameLogicalPartition_def, toricRBIMPartition_def,
    toricRBIMNormZMatch_def, toricRBIMNormZ_def]
  let h := toricReplicaField (u / (1 + u))
  have hexp_pos : 0 < Real.exp (2 * (L ^ 2 : ℝ) * R * h) := Real.exp_pos _
  have hterm : ∀ η : Fin R → ToricConfig L,
      Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) =
        Real.exp (2 * (L ^ 2 : ℝ) * R * h) * u ^ toricTotalFlipCount η := fun η ↦ by
    have hsum : h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e) =
        2 * (L ^ 2 : ℝ) * R * h + (-2 * h) * (toricTotalFlipCount η : ℝ) := by
      simp_rw [sum_isingSpin_eq_sub_card_cOfSpin, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      rw [← Nat.cast_sum, ← toricTotalFlipCount_def]
      ring
    have hexp_u : Real.exp ((-2 * h) * (toricTotalFlipCount η : ℝ)) =
        u ^ toricTotalFlipCount η := by
      rw [mul_comm, Real.exp_nat_mul, toricReplicaField_div_one_add hu]
    rw [hsum, Real.exp_add, hexp_u]
  have hden : (∑ η : Fin R → ToricConfig L,
      if ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
      then Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e))
      else 0) =
      Real.exp (2 * (L ^ 2 : ℝ) * R * h) *
        ∑ η : Fin R → ToricConfig L,
          if ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
          then u ^ toricTotalFlipCount η else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    split_ifs <;> [exact hterm η; exact (mul_zero _).symm]
  have hnum : (∑ η : Fin R → ToricConfig L,
      (if ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
      then Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e))
      else 0) * toricLogicalMatchFactor L R η) =
      Real.exp (2 * (L ^ 2 : ℝ) * R * h) *
        ∑ η : Fin R → ToricConfig L,
          (if ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
          then u ^ toricTotalFlipCount η else 0) * toricLogicalMatchFactor L R η := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    split_ifs <;> [rw [hterm η, mul_assoc]; simp]
  rw [hnum, hden, mul_div_mul_left _ _ hexp_pos.ne']

private lemma tendsto_exp_four_beta_mul_betaWeight (L R : ℕ) [NeZero L] [NeZero R]
    (hL : 2 ≤ L) (hR : 2 ≤ R) (η : Fin R → ToricConfig L)
    (hns : ¬ ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p) :
    Filter.Tendsto (fun β : ℝ ↦ Real.exp (4 * β) * toricBetaWeight L R β η) Filter.atTop
      (nhds (if toricReplicaDefectSum L R η = 4 then 4 else 0)) := by
  have hL1 : 1 ≤ L ^ 2 := by nlinarith
  let d : Fin R → ℕ := fun α ↦ (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card
  have hD_ge4 : 4 ≤ toricReplicaDefectSum L R η :=
    (toricReplicaDefectSum_eq_zero_or_four_le L R hL hR η).resolve_left hns
  have hrewrite : ∀ β : ℝ, Real.exp (4 * β) * toricBetaWeight L R β η =
      (Real.exp (4 * β) * (Real.cosh β)⁻¹ ^ 4) *
        (Real.cosh β)⁻¹ ^ (toricReplicaDefectSum L R η - 4) *
        ∏ α : Fin R, ((1 + Real.tanh β ^ (L ^ 2) *
          (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1))) then 1 else 0)) /
          (1 + Real.tanh β ^ (L ^ 2))) := fun β ↦ by
    rw [toricBetaWeight_def, Finset.prod_mul_distrib]
    have hprod_cosh : (∏ α : Fin R, (Real.cosh β ^ d α)⁻¹) =
        (Real.cosh β)⁻¹ ^ toricReplicaDefectSum L R η := by
      simp_rw [← inv_pow]
      rw [Finset.prod_pow_eq_pow_sum, toricReplicaDefectSum_def]
    have hsplit : (Real.cosh β)⁻¹ ^ toricReplicaDefectSum L R η =
        (Real.cosh β)⁻¹ ^ 4 * (Real.cosh β)⁻¹ ^ (toricReplicaDefectSum L R η - 4) := by
      rw [← pow_add, Nat.add_sub_cancel' hD_ge4]
    rw [hprod_cosh, hsplit]
    ring
  simp_rw [hrewrite]
  by_cases hD4 : toricReplicaDefectSum L R η = 4
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hD4).elim]
    have hnonzero_cnt : ((Finset.univ : Finset (Fin R)).filter (fun α ↦ d α ≠ 0)).card = 2 := by
      have hsub : ∀ α : Fin R, d α ≠ 0 → 2 ≤ d α := fun α hne ↦ by
        obtain ⟨m, hm⟩ := even_card_coboundary hL (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))
        dsimp only [d] at hne ⊢; omega
      have hsum_eq : ∑ α ∈ (Finset.univ : Finset (Fin R)).filter (fun α ↦ d α ≠ 0), d α = 4 := by
        rw [← hD4, toricReplicaDefectSum_def]
        exact Finset.sum_filter_ne_zero _
      have h2le : 2 * ((Finset.univ : Finset (Fin R)).filter (fun α ↦ d α ≠ 0)).card ≤ 4 := by
        calc 2 * ((Finset.univ : Finset (Fin R)).filter (fun α ↦ d α ≠ 0)).card
            = ∑ _ ∈ (Finset.univ : Finset (Fin R)).filter (fun α ↦ d α ≠ 0), 2 := by
              rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ ∑ α ∈ (Finset.univ : Finset (Fin R)).filter (fun α ↦ d α ≠ 0), d α :=
              Finset.sum_le_sum fun α hα ↦ hsub α (Finset.mem_filter.mp hα).2
          _ = 4 := hsum_eq
      have hgt1 : 2 ≤ ((Finset.univ : Finset (Fin R)).filter (fun α ↦ d α ≠ 0)).card := by
        by_contra hlt1
        push Not at hlt1
        have hlt2 : ((Finset.univ : Finset (Fin R)).filter (fun α ↦ d α ≠ 0)).card = 0 ∨
            ((Finset.univ : Finset (Fin R)).filter (fun α ↦ d α ≠ 0)).card = 1 := by omega
        rcases hlt2 with h0 | h1
        · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum_eq; omega
        · obtain ⟨α₀, hα₀⟩ := Finset.card_eq_one.mp h1
          have hsingle : d α₀ = 4 := by
            rw [hα₀, Finset.sum_singleton] at hsum_eq; exact hsum_eq
          have hcb := coboundary_eq_next_of_all_ne hR η α₀ fun α hne ↦ by
            have hnot : α ∉ (Finset.univ : Finset (Fin R)).filter (fun α' ↦ d α' ≠ 0) := by
              rw [hα₀, Finset.mem_singleton]; exact hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            exact (coboundary_symmDiff_eq_empty_iff _ _).mp (Finset.card_eq_zero.mp hnot)
          have hd0 : d α₀ = 0 := by
            dsimp only [d]; rw [(coboundary_symmDiff_eq_empty_iff _ _).mpr hcb, Finset.card_empty]
          omega
      omega
    have hprod_eq : ∀ β : ℝ,
        (∏ α : Fin R, ((1 + Real.tanh β ^ (L ^ 2) *
          (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1))) then 1 else 0)) /
          (1 + Real.tanh β ^ (L ^ 2)))) =
        (1 + Real.tanh β ^ (L ^ 2))⁻¹ ^ 2 := fun β ↦ by
      have hfac : ∀ α : Fin R,
          ((1 + Real.tanh β ^ (L ^ 2) *
            (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1))) then 1 else 0)) /
            (1 + Real.tanh β ^ (L ^ 2))) =
          if d α ≠ 0 then (1 + Real.tanh β ^ (L ^ 2))⁻¹ else 1 := fun α ↦ by
        by_cases hd0 : d α = 0
        · have hc : coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1))) :=
            (coboundary_symmDiff_eq_empty_iff _ _).mp (Finset.card_eq_zero.mp hd0)
          simp [hd0, hc, div_self (one_add_tanh_pow_pos hL1 β).ne']
        · have hc : coboundary (cOfSpin (η α)) ≠ coboundary (cOfSpin (η (α + 1))) :=
            fun heq ↦ hd0 (by
              dsimp only [d]
              rw [(coboundary_symmDiff_eq_empty_iff _ _).mpr heq, Finset.card_empty])
          simp [hd0, hc, one_div]
      simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        hnonzero_cnt]
    simp_rw [hD4, Nat.sub_self, pow_zero, mul_one, hprod_eq]
    exact (tendsto_oneFlipBetaFactor_atTop L).congr fun β ↦ by ring
  · rw [ite_eq_right_iff.mpr fun heq ↦ (hD4 heq).elim]
    have hgt : 1 ≤ toricReplicaDefectSum L R η - 4 := by omega
    have hinv_pow : Filter.Tendsto
        (fun β : ℝ ↦ (Real.cosh β)⁻¹ ^ (toricReplicaDefectSum L R η - 4))
        Filter.atTop (nhds 0) := by
      have hpow0 : (0 : ℝ) ^ (toricReplicaDefectSum L R η - 4) = 0 := zero_pow (by omega)
      rw [← hpow0]
      exact tendsto_inv_cosh_atTop_local.pow (toricReplicaDefectSum L R η - 4)
    have hprod_bound : ∀ᶠ β : ℝ in Filter.atTop,
        0 ≤ (∏ α : Fin R, ((1 + Real.tanh β ^ (L ^ 2) *
          (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1))) then 1 else 0)) /
          (1 + Real.tanh β ^ (L ^ 2)))) ∧
        (∏ α : Fin R, ((1 + Real.tanh β ^ (L ^ 2) *
          (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1))) then 1 else 0)) /
          (1 + Real.tanh β ^ (L ^ 2)))) ≤ 1 := by
      refine Filter.eventually_atTop.mpr ⟨0, fun β hβ ↦ ?_⟩
      have ht_nn : 0 ≤ Real.tanh β ^ (L ^ 2) := pow_nonneg (tanh_nonneg_of_nonneg hβ) _
      refine ⟨Finset.prod_nonneg fun α _ ↦ div_nonneg (by split_ifs <;> linarith)
          (one_add_tanh_pow_pos hL1 β).le,
        Finset.prod_le_one₀ (fun α _ ↦ div_nonneg (by split_ifs <;> linarith)
          (one_add_tanh_pow_pos hL1 β).le)
          (fun α _ ↦ div_le_one_of_le₀ (by split_ifs <;> linarith) (by linarith))⟩
    have h4_le : ∀ β : ℝ, Real.exp (4 * β) * (Real.cosh β)⁻¹ ^ 4 ≤ 16 := fun β ↦ by
      have hle4 : (Real.cosh β)⁻¹ ^ 4 ≤ (2 * Real.exp (-β)) ^ 4 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos β).le) (inv_cosh_le_two_exp_neg β) 4
      calc Real.exp (4 * β) * (Real.cosh β)⁻¹ ^ 4
          ≤ Real.exp (4 * β) * (2 * Real.exp (-β)) ^ 4 :=
            mul_le_mul_of_nonneg_left hle4 (Real.exp_pos _).le
        _ = 16 * (Real.exp (4 * β) * (Real.exp (-β)) ^ 4) := by ring
        _ = 16 := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, show 4 * β + (4 : ℕ) * (-β) = 0 by ring,
              Real.exp_zero, mul_one]
    have hfront : Filter.Tendsto (fun β : ℝ ↦ (Real.exp (4 * β) * (Real.cosh β)⁻¹ ^ 4) *
        (Real.cosh β)⁻¹ ^ (toricReplicaDefectSum L R η - 4)) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hinv_pow.const_mul (16 : ℝ))
        (fun β ↦ by positivity [Real.cosh_pos β])
        (fun β ↦ mul_le_mul_of_nonneg_right (h4_le β) (by positivity [Real.cosh_pos β]))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfront
      (hprod_bound.mono fun β hβ ↦ mul_nonneg (by positivity [Real.cosh_pos β]) hβ.1)
      (hprod_bound.mono fun β hβ ↦ mul_le_of_le_one_right
        (by positivity [Real.cosh_pos β]) hβ.2)

private lemma tendsto_exp_mul_log_one_add {f : ℝ → ℝ} {L : ℝ}
    (hf_lim : Filter.Tendsto (fun β ↦ Real.exp (4 * β) * f β) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun β ↦ Real.exp (4 * β) * Real.log (1 + f β)) Filter.atTop (nhds L) := by
  let g : ℝ → ℝ := fun x ↦ if x = 0 then 1 else Real.log (1 + x) / x
  have hf0 : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun β : ℝ ↦ 4 * β) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop (by norm_num)
    have hexp0 : Filter.Tendsto (fun β : ℝ ↦ Real.exp (-4 * β)) Filter.atTop (nhds 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).congr fun β ↦ by simp [neg_mul]
    have h1 := hexp0.mul hf_lim
    rw [zero_mul] at h1
    refine h1.congr fun β ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    norm_num
  have hg_lim : Filter.Tendsto g (nhds 0) (nhds 1) := by
    have hder : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)
    have hslope := hder.tendsto_slope_zero
    simp only [zero_add, smul_eq_mul] at hslope
    rw [Metric.tendsto_nhdsWithin_nhds] at hslope
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hmem⟩ := hslope ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simpa [g] using hε
    · simpa [g, hx0, div_eq_mul_inv, mul_comm] using hmem hx0 hx
  have hprod := hf_lim.mul (hg_lim.comp hf0)
  rw [mul_one] at hprod
  refine hprod.congr fun β ↦ ?_
  by_cases hf_eq : f β = 0
  · simp [hf_eq]
  · simp only [Function.comp_apply, g, hf_eq, ↓reduceIte]
    field_simp [hf_eq]

private lemma toricBetaWeight_eq_one_of_sync {L R : ℕ} [NeZero L] [NeZero R] (β : ℝ)
    {η : Fin R → ToricConfig L}
    (hs : ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p) :
    toricBetaWeight L R β η = 1 := by
  have hL1 : 1 ≤ L ^ 2 := by
    have : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    nlinarith
  rw [toricBetaWeight_def]
  refine Finset.prod_eq_one fun α _ ↦ ?_
  have hc : coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1))) :=
    (coboundary_cOfSpin_eq_iff _ _).mpr (hs α)
  have hcb0 : (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card = 0 := by
    rw [(coboundary_symmDiff_eq_empty_iff _ _).mpr hc, Finset.card_empty]
  simp [hc, hcb0, div_self (one_add_tanh_pow_pos hL1 β).ne']

private lemma tendsto_exp_defect_sum (L R : ℕ) [NeZero L] [NeZero R] (hL : 2 ≤ L) (hR : 2 ≤ R)
    (w : (Fin R → ToricConfig L) → ℝ) :
    Filter.Tendsto
      (fun β : ℝ ↦ Real.exp (4 * β) *
        ∑ η : Fin R → ToricConfig L,
          if ¬ ∀ α : Fin R, ∀ p : ToricSite L,
              plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
          then toricBetaWeight L R β η * w η else 0)
      Filter.atTop
      (nhds (4 * ∑ η : Fin R → ToricConfig L,
        if toricReplicaDefectSum L R η = 4 then w η else 0)) := by
  classical
  have hexp_sum : (fun β : ℝ ↦ Real.exp (4 * β) *
      ∑ η : Fin R → ToricConfig L,
        if ¬ ∀ α : Fin R, ∀ p : ToricSite L,
            plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
        then toricBetaWeight L R β η * w η else 0) = fun β : ℝ ↦
      ∑ η : Fin R → ToricConfig L,
        if ¬ ∀ α : Fin R, ∀ p : ToricSite L,
            plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
        then (Real.exp (4 * β) * toricBetaWeight L R β η) * w η else 0 := by
    ext β; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ by split_ifs <;> ring
  rw [hexp_sum]
  have hterm_lim : ∀ η : Fin R → ToricConfig L, Filter.Tendsto (fun β : ℝ ↦
      if ¬ ∀ α : Fin R, ∀ p : ToricSite L,
          plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
      then (Real.exp (4 * β) * toricBetaWeight L R β η) * w η else 0)
      Filter.atTop (nhds (if toricReplicaDefectSum L R η = 4 then 4 * w η else 0)) := fun η ↦ by
    by_cases hs : ∀ α : Fin R, ∀ p : ToricSite L,
        plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
    · have hd0 : toricReplicaDefectSum L R η = 0 := by
        rw [toricReplicaDefectSum_def]
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        rw [(coboundary_symmDiff_eq_empty_iff _ _).mpr
          ((coboundary_cOfSpin_eq_iff _ _).mpr (hs α)), Finset.card_empty]
      have hnot : ¬ (¬ ∀ α : Fin R, ∀ p : ToricSite L,
          plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p) := not_not.mpr hs
      rw [ite_eq_right_iff.mpr fun hy ↦ by omega]
      simp only [hnot, ↓reduceIte]
      exact tendsto_const_nhds
    · have ht := (tendsto_exp_four_beta_mul_betaWeight L R hL hR η hs).mul_const (w η)
      have hlim_eq : (if toricReplicaDefectSum L R η = 4 then (4 : ℝ) else 0) * w η =
          if toricReplicaDefectSum L R η = 4 then 4 * w η else 0 := by
        split_ifs <;> ring
      rw [hlim_eq] at ht
      refine ht.congr fun β ↦ ?_
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hs).elim]
  have hsum_eq : (∑ η : Fin R → ToricConfig L,
      if toricReplicaDefectSum L R η = 4 then 4 * w η else 0) =
      4 * ∑ η : Fin R → ToricConfig L,
        if toricReplicaDefectSum L R η = 4 then w η else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ by split_ifs <;> ring
  rw [← hsum_eq]
  exact tendsto_sum_finset_real_local Finset.univ Filter.atTop _ _ fun η _ ↦ hterm_lim η

/-- Exact `e^{-4β} → 0⁺` asymptotic coefficient of the excess `S^(R)(β, p(u)) - S^(R)_RBIM(p(u))`
for `2 ≤ L, 2 ≤ R` and `0 < u` (`p = u / (1 + u)`) (SI Eqs. S102–S103). -/
theorem tendsto_exp_mul_renyi_sub_rbim_atTop (L R : ℕ) [NeZero L] [NeZero R] (hL : 2 ≤ L)
    (hR : 2 ≤ R) {u : ℝ} (hu : 0 < u) :
    Filter.Tendsto
      (fun β : ℝ ↦ Real.exp (4 * β) *
        (toricRenyiAqecRelEnt L R hL β (u / (1 + u))
            (div_nonneg hu.le (by linarith)) ((div_le_one (by linarith)).mpr (by linarith)) -
          toricRBIMRenyiRelEnt L R (u / (1 + u))))
      Filter.atTop (nhds (toricFirstOrderBetaCoeff L R u)) := by
  classical
  let Etot : ℝ → ℝ := fun β ↦ ∑ η : Fin R → ToricConfig L,
    if ¬ ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
    then toricBetaWeight L R β η * u ^ toricTotalFlipCount η else 0
  let Ematch : ℝ → ℝ := fun β ↦ ∑ η : Fin R → ToricConfig L,
    if ¬ ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
    then toricBetaWeight L R β η * (u ^ toricTotalFlipCount η * toricLogicalMatchFactor L R η)
    else 0
  have hZ_split : ∀ β : ℝ, toricNormZ L R β u = toricRBIMNormZ L R u + Etot β := fun β ↦ by
    rw [toricNormZ_def, toricRBIMNormZ_def]
    dsimp only [Etot]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    by_cases hs : ∀ α : Fin R, ∀ p : ToricSite L,
        plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hs).elim,
        ite_eq_right_iff.mpr fun hn ↦ (hn hs).elim,
        toricBetaWeight_eq_one_of_sync β hs, one_mul, add_zero]
    · rw [ite_eq_right_iff.mpr fun hy ↦ (hs hy).elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn hs).elim, zero_add]
  have hZM_split : ∀ β : ℝ, toricNormZMatch L R β u = toricRBIMNormZMatch L R u + Ematch β :=
    fun β ↦ by
      rw [toricNormZMatch_def, toricRBIMNormZMatch_def]
      dsimp only [Ematch]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      by_cases hs : ∀ α : Fin R, ∀ p : ToricSite L,
          plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hs).elim,
          ite_eq_right_iff.mpr fun hn ↦ (hn hs).elim,
          toricBetaWeight_eq_one_of_sync β hs, one_mul, add_zero]
      · rw [ite_eq_right_iff.mpr fun hy ↦ (hs hy).elim,
          ite_eq_left_iff.mpr fun hn ↦ (hn hs).elim, zero_mul, zero_add, mul_assoc]
  have hEtot_lim := tendsto_exp_defect_sum L R hL hR (fun η ↦ u ^ toricTotalFlipCount η)
  have hEmatch_lim := tendsto_exp_defect_sum L R hL hR
    (fun η ↦ u ^ toricTotalFlipCount η * toricLogicalMatchFactor L R η)
  have hZinf_pos := toricRBIMNormZ_pos L R hu.le
  have hZMinf_pos := toricRBIMNormZMatch_pos L R hu.le
  have hlog1 := tendsto_exp_mul_log_one_add
    (f := fun β ↦ Ematch β / toricRBIMNormZMatch L R u)
    ((hEmatch_lim.div_const (toricRBIMNormZMatch L R u)).congr fun β ↦ by
      dsimp only [Ematch]; ring)
  have hlog2 := tendsto_exp_mul_log_one_add
    (f := fun β ↦ Etot β / toricRBIMNormZ L R u)
    ((hEtot_lim.div_const (toricRBIMNormZ L R u)).congr fun β ↦ by
      dsimp only [Etot]; ring)
  have hcomb := (hlog1.sub hlog2).const_mul (1 - (R : ℝ))⁻¹
  rw [← toricFirstOrderBetaCoeff_def] at hcomb
  refine hcomb.congr fun β ↦ ?_
  rw [toricRenyiAqecRelEnt_eq_normZ L R hL β hu, toricRBIMRenyiRelEnt_eq_normZ L R hu,
    hZ_split, hZM_split]
  have hZM_pos := toricNormZMatch_pos_of_nonneg L R β hu.le
  have hZ_pos := toricNormZ_pos_of_nonneg L R β hu.le
  rw [hZM_split] at hZM_pos
  rw [hZ_split] at hZ_pos
  have hlog_eq : Real.log ((toricRBIMNormZMatch L R u + Ematch β) /
        (toricRBIMNormZ L R u + Etot β)) -
      Real.log (toricRBIMNormZMatch L R u / toricRBIMNormZ L R u) =
      Real.log (1 + Ematch β / toricRBIMNormZMatch L R u) -
        Real.log (1 + Etot β / toricRBIMNormZ L R u) := by
    rw [Real.log_div hZM_pos.ne' hZ_pos.ne', Real.log_div hZMinf_pos.ne' hZinf_pos.ne',
      show 1 + Ematch β / toricRBIMNormZMatch L R u =
        (toricRBIMNormZMatch L R u + Ematch β) / toricRBIMNormZMatch L R u by
        field_simp [hZMinf_pos.ne'],
      show 1 + Etot β / toricRBIMNormZ L R u =
        (toricRBIMNormZ L R u + Etot β) / toricRBIMNormZ L R u by
        field_simp [hZinf_pos.ne'],
      Real.log_div hZM_pos.ne' hZMinf_pos.ne', Real.log_div hZ_pos.ne' hZinf_pos.ne']
    ring
  rw [show (1 - (R : ℝ))⁻¹ *
        (Real.exp (4 * β) * Real.log (1 + Ematch β / toricRBIMNormZMatch L R u) -
          Real.exp (4 * β) * Real.log (1 + Etot β / toricRBIMNormZ L R u)) =
      Real.exp (4 * β) * (1 - (R : ℝ))⁻¹ *
        (Real.log (1 + Ematch β / toricRBIMNormZMatch L R u) -
          Real.log (1 + Etot β / toricRBIMNormZ L R u)) by ring, ← hlog_eq]
  ring

private lemma tendsto_rbimNormZ_weighted (L R : ℕ) [NeZero L] [NeZero R]
    (w : (Fin R → ToricConfig L) → ℝ) (hw : w (toricGroundConfig L R) = 1) :
    Filter.Tendsto
      (fun u : ℝ ↦ ∑ η : Fin R → ToricConfig L,
        (if ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
          then u ^ toricTotalFlipCount η else 0) * w η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont : Continuous (fun u : ℝ ↦ ∑ η : Fin R → ToricConfig L,
      (if ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
        then u ^ toricTotalFlipCount η else 0) * w η) :=
    continuous_sum_finset _ _ fun η _ ↦ by
      by_cases hs : ∀ α : Fin R, ∀ p : ToricSite L,
          plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
      · simp_rw [ite_eq_left_iff.mpr fun hn ↦ (hn hs).elim]
        exact (continuous_pow _).mul continuous_const
      · simp_rw [ite_eq_right_iff.mpr fun hy ↦ (hs hy).elim, zero_mul]
        exact continuous_const
  have h0 : (∑ η : Fin R → ToricConfig L,
      (if ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
        then (0 : ℝ) ^ toricTotalFlipCount η else 0) * w η) = 1 := by
    rw [Finset.sum_eq_single (toricGroundConfig L R)]
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn (plaquetteSpin_toricGroundConfig_sync L R)).elim,
        toricTotalFlipCount_toricGroundConfig, pow_zero, hw, mul_one]
    · intro η _ hη
      have hk : toricTotalFlipCount η ≠ 0 := mt (toricTotalFlipCount_eq_zero_iff η).mp hη
      split_ifs
      · rw [zero_pow hk, zero_mul]
      · exact zero_mul _
    · intro h; exact (h (Finset.mem_univ _)).elim
  have ht := hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))
  rw [ContinuousWithinAt, h0] at ht
  exact ht

private lemma tendsto_defect_four_div_u (L R : ℕ) [NeZero L] [NeZero R]
    (w : (Fin R → ToricConfig L) → ℝ) :
    Filter.Tendsto
      (fun u : ℝ ↦ (4 * ∑ η : Fin R → ToricConfig L,
        if toricReplicaDefectSum L R η = 4 then u ^ toricTotalFlipCount η * w η else 0) / u)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (4 * ∑ η : Fin R → ToricConfig L,
        if toricReplicaDefectSum L R η = 4
        then (0 : ℝ) ^ (toricTotalFlipCount η - 1) * w η else 0)) := by
  let num : ℝ → ℝ := fun u ↦ 4 * ∑ η : Fin R → ToricConfig L,
    if toricReplicaDefectSum L R η = 4 then u ^ (toricTotalFlipCount η - 1) * w η else 0
  have hcont : Continuous num := by
    refine continuous_const.mul (continuous_sum_finset _ _ fun η _ ↦ ?_)
    split_ifs
    · exact (continuous_pow _).mul continuous_const
    · exact continuous_const
  have ht := hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))
  refine ht.congr' (eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦ ?_)
  dsimp only [num]
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  by_cases hd : toricReplicaDefectSum L R η = 4
  · have hk_pos : 1 ≤ toricTotalFlipCount η := by
      by_contra hlt
      have hk0 : toricTotalFlipCount η = 0 := by omega
      rw [(toricTotalFlipCount_eq_zero_iff η).mp hk0,
        toricReplicaDefectSum_toricGroundConfig] at hd
      omega
    have hu_pow : u ^ toricTotalFlipCount η * w η / u = u ^ (toricTotalFlipCount η - 1) * w η := by
      nth_rw 1 [show toricTotalFlipCount η = (toricTotalFlipCount η - 1) + 1 by omega]
      rw [pow_succ, mul_assoc, mul_comm u _, ← mul_assoc, mul_div_cancel_right₀ _ hu.ne']
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hd).elim,
      ite_eq_left_iff.mpr fun hn ↦ (hn hd).elim, hu_pow]
  · rw [ite_eq_right_iff.mpr fun hy ↦ (hd hy).elim,
      ite_eq_right_iff.mpr fun hy ↦ (hd hy).elim, zero_div]

private lemma defect_four_zero_pow_mul (L R : ℕ) [NeZero L] [NeZero R] (hL : 2 ≤ L) (hR : 2 ≤ R)
    (w : (Fin R → ToricConfig L) → ℝ) :
    (∑ η : Fin R → ToricConfig L,
      if toricReplicaDefectSum L R η = 4
      then (0 : ℝ) ^ (toricTotalFlipCount η - 1) * w η else 0) =
    ∑ x : Fin R × ToricEdge L, w (toricSingleFlipConfig x.1 x.2) := by
  let S := (Finset.univ : Finset (Fin R × ToricEdge L)).image
    (fun x ↦ toricSingleFlipConfig x.1 x.2)
  have hsum_eq : (∑ η : Fin R → ToricConfig L,
      if toricReplicaDefectSum L R η = 4
      then (0 : ℝ) ^ (toricTotalFlipCount η - 1) * w η else 0) = ∑ η ∈ S, w η := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun η hη ↦ ?_
      rcases Finset.mem_image.mp hη with ⟨⟨α₀, e₀⟩, _, rfl⟩
      rw [ite_eq_left_iff.mpr fun hn ↦
          (hn (toricReplicaDefectSum_toricSingleFlipConfig L R hL hR α₀ e₀)).elim,
        toricTotalFlipCount_toricSingleFlipConfig, Nat.sub_self, pow_zero, one_mul]
    · intro η _ hη
      by_cases hk1 : toricTotalFlipCount η = 1
      · obtain ⟨α₀, e₀, rfl⟩ := (toricTotalFlipCount_eq_one_iff η).mp hk1
        exact (hη (Finset.mem_image_of_mem _ (Finset.mem_univ (α₀, e₀)))).elim
      · by_cases hk0 : toricTotalFlipCount η = 0
        · rw [(toricTotalFlipCount_eq_zero_iff η).mp hk0,
            ite_eq_right_iff.mpr fun hy ↦ by
              rw [toricReplicaDefectSum_toricGroundConfig] at hy; omega]
        · rw [zero_pow (by omega), zero_mul, ite_self]
  rw [hsum_eq, Finset.sum_image (fun x _ y _ h ↦ toricSingleFlipConfig_injective L R h)]

/-- Small-noise `u = e^{-2h} → 0⁺` limit of `toricFirstOrderBetaCoeff L R u / u` equals
`8 L R / (R - 1)` (SI Eq. S102). -/
theorem tendsto_toricFirstOrderBetaCoeff_div_u_nhdsWithin (L R : ℕ) [NeZero L] [NeZero R]
    (hL : 2 ≤ L) (hR : 2 ≤ R) :
    Filter.Tendsto (fun u : ℝ ↦ toricFirstOrderBetaCoeff L R u / u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (8 * (L : ℝ) * R / ((R : ℝ) - 1))) := by
  have hZinf : Filter.Tendsto (toricRBIMNormZ L R) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    refine (tendsto_rbimNormZ_weighted L R (fun _ ↦ 1) rfl).congr fun u ↦ ?_
    rw [toricRBIMNormZ_def]
    refine Finset.sum_congr rfl fun η _ ↦ by ring
  have hZMinf : Filter.Tendsto (toricRBIMNormZMatch L R) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    (tendsto_rbimNormZ_weighted L R (toricLogicalMatchFactor L R)
      (toricLogicalMatchFactor_toricGroundConfig L R)).congr fun u ↦
      (toricRBIMNormZMatch_def L R u).symm
  have hLtot : Filter.Tendsto (fun u : ℝ ↦ (4 * ∑ η : Fin R → ToricConfig L,
      if toricReplicaDefectSum L R η = 4 then u ^ toricTotalFlipCount η else 0) / u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * (2 * (L : ℝ) ^ 2 * R))) := by
    have ht : Filter.Tendsto (fun u : ℝ ↦ (4 * ∑ η : Fin R → ToricConfig L,
        if toricReplicaDefectSum L R η = 4 then u ^ toricTotalFlipCount η else 0) / u)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * ∑ η : Fin R → ToricConfig L,
          if toricReplicaDefectSum L R η = 4
          then (0 : ℝ) ^ (toricTotalFlipCount η - 1) * 1 else 0)) :=
      (tendsto_defect_four_div_u L R (fun _ ↦ 1)).congr fun u ↦ by simp
    have hsum : (4 * ∑ η : Fin R → ToricConfig L,
        if toricReplicaDefectSum L R η = 4
        then (0 : ℝ) ^ (toricTotalFlipCount η - 1) * 1 else 0) =
        4 * (2 * (L : ℝ) ^ 2 * R) := by
      rw [defect_four_zero_pow_mul L R hL hR, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, card_toricEdge, nsmul_eq_mul, mul_one]
      push_cast; ring
    rw [hsum] at ht
    exact ht
  have hLmatch : Filter.Tendsto (fun u : ℝ ↦ (4 * ∑ η : Fin R → ToricConfig L,
      if toricReplicaDefectSum L R η = 4
      then u ^ toricTotalFlipCount η * toricLogicalMatchFactor L R η else 0) / u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * (2 * (L : ℝ) ^ 2 * R - 2 * (L : ℝ) * R))) := by
    have ht := tendsto_defect_four_div_u L R (toricLogicalMatchFactor L R)
    have hsum : (4 * ∑ η : Fin R → ToricConfig L,
        if toricReplicaDefectSum L R η = 4
        then (0 : ℝ) ^ (toricTotalFlipCount η - 1) * toricLogicalMatchFactor L R η else 0) =
        4 * (2 * (L : ℝ) ^ 2 * R - 2 * (L : ℝ) * R) := by
      rw [defect_four_zero_pow_mul L R hL hR]
      have hfac : ∀ x : Fin R × ToricEdge L,
          toricLogicalMatchFactor L R (toricSingleFlipConfig x.1 x.2) =
          if x.2 ∉ logicalZLoop1 L ∪ logicalZLoop2 L then (1 : ℝ) else 0 := fun x ↦ by
        rw [toricLogicalMatchFactor_toricSingleFlipConfig hR x.1 x.2]
        split_ifs <;> simp
      simp_rw [hfac, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        card_singleFlipConfigs_noncrossing L R, nsmul_eq_mul, mul_one]
      have hle : 2 * L * R ≤ 2 * L ^ 2 * R :=
        Nat.mul_le_mul_right R (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by norm_num) L))
      rw [Nat.cast_sub hle]
      push_cast; ring
    rw [hsum] at ht
    exact ht
  have hcomb := ((hLmatch.div hZMinf one_ne_zero).sub (hLtot.div hZinf one_ne_zero)).const_mul
    (1 - (R : ℝ))⁻¹
  have hR_ne : (R : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hval : (1 - (R : ℝ))⁻¹ *
      (4 * (2 * (L : ℝ) ^ 2 * R - 2 * (L : ℝ) * R) / 1 -
        4 * (2 * (L : ℝ) ^ 2 * R) / 1) = 8 * (L : ℝ) * R / ((R : ℝ) - 1) := by
    rw [show (1 - (R : ℝ)) = -((R : ℝ) - 1) by ring, inv_neg]
    field_simp [hR_ne]
    ring
  rw [hval] at hcomb
  refine hcomb.congr fun u ↦ ?_
  simp only [Pi.div_apply]
  rw [toricFirstOrderBetaCoeff_def]
  ring

/-- Thermodynamic divergence `L → ∞` of the `exp(-2h - 4β)` asymptotic coefficient
`8 L R / (R - 1)` for fixed `2 ≤ R` (SI Eqs. S102, S104). -/
theorem tendsto_si_eq_S102_coeff_atTop_L (R : ℕ) (hR : 2 ≤ R) :
    Filter.Tendsto (fun L : ℕ ↦ 8 * (L : ℝ) * R / ((R : ℝ) - 1))
      Filter.atTop Filter.atTop := by
  have hR_pos : 0 < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hc_pos : 0 < 8 * (R : ℝ) / ((R : ℝ) - 1) := by
    have hR0 : (0 : ℝ) < R := by positivity
    positivity
  have h1 := tendsto_natCast_atTop_atTop.atTop_mul_const hc_pos
  refine h1.congr fun L ↦ by ring

/-- Factor-8 discrepancy witness between Main Text Eq. (15) and SI Eq. (S102): for all `2 ≤ L`
and `2 ≤ R`, Main Text Eq. (15)'s `√(n/2) / (1 - 1/R)` equals `L R / (R - 1)`, whereas the true
`exp(-2h - 4β)` asymptotic coefficient `8 L R / (R - 1)` equals `8` times Main Text Eq. (15) and is
strictly unequal to it. -/
theorem main_eq_15_vs_si_eq_S102_discrepancy (L R : ℕ) (hL : 2 ≤ L) (hR : 2 ≤ R) :
    let _ : NeZero L := ⟨by omega⟩
    let mainCoeff := Real.sqrt (((Fintype.card (ToricEdge L) : ℝ)) / 2) / (1 - 1 / (R : ℝ))
    let siCoeff := 8 * (L : ℝ) * R / ((R : ℝ) - 1)
    mainCoeff = (L : ℝ) * R / ((R : ℝ) - 1) ∧
      siCoeff = 8 * mainCoeff ∧
      siCoeff ≠ mainCoeff := by
  let _ : NeZero L := ⟨by omega⟩
  have hR_pos : (0 : ℝ) < R := by positivity
  have hR_sub : (0 : ℝ) < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hL_pos : (0 : ℝ) < L := by positivity
  have hmain : Real.sqrt (((Fintype.card (ToricEdge L) : ℝ)) / 2) / (1 - 1 / (R : ℝ)) =
      (L : ℝ) * R / ((R : ℝ) - 1) := by
    rw [card_toricEdge]
    push_cast
    rw [show 2 * (L : ℝ) ^ 2 / 2 = (L : ℝ) ^ 2 by ring, Real.sqrt_sq hL_pos.le]
    field_simp [hR_pos.ne', hR_sub.ne']
  refine ⟨hmain, by rw [hmain]; ring, ?_⟩
  rw [hmain]
  have hpos : 0 < (L : ℝ) * R / ((R : ℝ) - 1) := by positivity
  intro heq
  have heq' : 8 * ((L : ℝ) * R / ((R : ℝ) - 1)) = (L : ℝ) * R / ((R : ℝ) - 1) := by
    rw [← mul_div_assoc, ← mul_assoc]
    exact heq
  linarith

end Papers.arxiv_2312_16991
