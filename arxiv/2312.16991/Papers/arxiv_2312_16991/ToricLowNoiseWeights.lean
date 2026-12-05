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

public import Papers.arxiv_2312_16991.ToricReplicaLimits

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Toric Code Low-Noise Weights, 1-Flip Combinatorics, and `u → 0⁺` Derivatives

Formalizes the low-noise `1`-flip excitation analysis and small-noise `u = e^{-2h} → 0⁺`
derivative expansion for the imperfectly POVM-prepared 2D toric code:

1. Ground-state and single-flip replica configurations (`toricGroundConfig`,
   `toricSingleFlipConfig`), total flip count `toricTotalFlipCount`, exact counts `2 L² R` and
   `2 L R`, and the logical matching indicator on `toricSingleFlipConfig` (SI Eqs. S99–S100).
2. Exact 1-flip excitation energy `2h + 4 log cosh β + 2 log(1 + tanh^(L²) β)`
   (`toricReplicaH_singleFlip_sub_ground`) and low-temperature `β → +∞` limit `4`
   (`tendsto_oneFlipBetaFactor_atTop`).
3. Ground-normalized Boltzmann weights `toricBetaWeight` and partition polynomials
   `toricNormZ`, `toricNormZMatch` in `u = e^{-2h}`, plus the exact `u = 0` derivative
   `(2 L R / (R - 1)) cosh⁻⁴ β (1 + tanh^(L²) β)⁻²` (`hasDerivAt_toricRenyiRelEnt_u_zero`)
   and its `β → +∞` and `L → ∞` limits (SI Eq. S105).

All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Supplemental
Information Sec. SIII, Eqs. (S99)–(S100) and (S105).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_16991

/-! ### Exact 1-Flip Excitation Energy and Combinatorial Classification -/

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

/-- All-`+1` ground-state replica spin configuration `η_e^(α) = +1`. -/
def toricGroundConfig (L R : ℕ) : Fin R → ToricConfig L :=
  fun _ _ ↦ true

/-- Definitional expansion of `toricGroundConfig`. -/
theorem toricGroundConfig_def (L R : ℕ) :
    toricGroundConfig L R = fun (_ : Fin R) (_ : ToricEdge L) ↦ true := by rfl

/-- Coordinatewise evaluation of `toricGroundConfig`. -/
@[simp, grind =]
theorem toricGroundConfig_apply (L R : ℕ) (α : Fin R) (e : ToricEdge L) :
    toricGroundConfig L R α e = true := by rfl

/-- Single-spin-flip replica configuration differing from `toricGroundConfig` only at `(α₀, e₀)`. -/
def toricSingleFlipConfig {L R : ℕ} (α₀ : Fin R) (e₀ : ToricEdge L) :
    Fin R → ToricConfig L :=
  fun α e ↦ if α = α₀ ∧ e = e₀ then false else true

/-- Definitional expansion of `toricSingleFlipConfig`. -/
theorem toricSingleFlipConfig_def {L R : ℕ} (α₀ : Fin R) (e₀ : ToricEdge L) :
    toricSingleFlipConfig α₀ e₀ = fun α e ↦ if α = α₀ ∧ e = e₀ then false else true := by rfl

/-- Coordinatewise evaluation of `toricSingleFlipConfig`. -/
@[simp, grind =]
theorem toricSingleFlipConfig_apply {L R : ℕ} (α₀ : Fin R) (e₀ : ToricEdge L)
    (α : Fin R) (e : ToricEdge L) :
    toricSingleFlipConfig α₀ e₀ α e = if α = α₀ ∧ e = e₀ then false else true := by rfl

/-- Ground-state replica Hamiltonian `toricReplicaH L R β h (toricGroundConfig L R)`. -/
def toricReplicaGroundH (L R : ℕ) [NeZero L] [NeZero R] (β h : ℝ) : ℝ :=
  toricReplicaH L R β h (toricGroundConfig L R)

/-- Definitional expansion of `toricReplicaGroundH`. -/
theorem toricReplicaGroundH_def (L R : ℕ) [NeZero L] [NeZero R] (β h : ℝ) :
    toricReplicaGroundH L R β h = toricReplicaH L R β h (toricGroundConfig L R) := by rfl

/-- Total number of flipped (`false`, `-1`) spins across all replicas and edges. -/
def toricTotalFlipCount {L R : ℕ} [NeZero L] (η : Fin R → ToricConfig L) : ℕ :=
  ∑ α : Fin R, (cOfSpin (η α)).card

/-- Definitional expansion of `toricTotalFlipCount`. -/
theorem toricTotalFlipCount_def {L R : ℕ} [NeZero L] (η : Fin R → ToricConfig L) :
    toricTotalFlipCount η = ∑ α : Fin R, (cOfSpin (η α)).card := by rfl

@[simp]
private lemma cOfSpin_toricGroundConfig (L R : ℕ) [NeZero L] (α : Fin R) :
    cOfSpin (toricGroundConfig L R α) = ∅ := by
  ext e; simp

@[simp]
private lemma cOfSpin_toricSingleFlipConfig {L R : ℕ} [NeZero L] (α₀ : Fin R) (e₀ : ToricEdge L)
    (α : Fin R) :
    cOfSpin (toricSingleFlipConfig α₀ e₀ α) = if α = α₀ then {e₀} else ∅ := by
  ext e
  by_cases hα : α = α₀ <;> by_cases he : e = e₀ <;> simp [hα, he]

/-- `toricTotalFlipCount η = 0` iff `η = toricGroundConfig L R`. -/
theorem toricTotalFlipCount_eq_zero_iff {L R : ℕ} [NeZero L] (η : Fin R → ToricConfig L) :
    toricTotalFlipCount η = 0 ↔ η = toricGroundConfig L R := by
  rw [toricTotalFlipCount_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext α e
    have h0 : cOfSpin (η α) = ∅ := Finset.card_eq_zero.mp (h α (Finset.mem_univ α))
    by_contra hfalse
    have hfe : η α e = false := Bool.eq_false_iff.mpr hfalse
    have hmem : e ∈ cOfSpin (η α) := (mem_cOfSpin_iff (η α) e).mpr hfe
    rw [h0] at hmem
    exact Finset.notMem_empty e hmem
  · intro h α _
    rw [h, cOfSpin_toricGroundConfig, Finset.card_empty]

/-- `toricTotalFlipCount` vanishes on `toricGroundConfig`. -/
@[simp]
theorem toricTotalFlipCount_toricGroundConfig (L R : ℕ) [NeZero L] :
    toricTotalFlipCount (toricGroundConfig L R) = 0 :=
  (toricTotalFlipCount_eq_zero_iff _).mpr rfl

/-- `toricTotalFlipCount` equals `1` on every `toricSingleFlipConfig`. -/
@[simp]
theorem toricTotalFlipCount_toricSingleFlipConfig {L R : ℕ} [NeZero L]
    (α₀ : Fin R) (e₀ : ToricEdge L) :
    toricTotalFlipCount (toricSingleFlipConfig α₀ e₀) = 1 := by
  rw [toricTotalFlipCount_def]
  simp_rw [cOfSpin_toricSingleFlipConfig]
  rw [Finset.sum_eq_single α₀]
  · simp
  · intro α _ hα; simp [hα]
  · intro h; exact (h (Finset.mem_univ α₀)).elim

/-- `toricTotalFlipCount η = 1` iff `η` is a single-spin-flip configuration. -/
theorem toricTotalFlipCount_eq_one_iff {L R : ℕ} [NeZero L] (η : Fin R → ToricConfig L) :
    toricTotalFlipCount η = 1 ↔
      ∃ α₀ : Fin R, ∃ e₀ : ToricEdge L, η = toricSingleFlipConfig α₀ e₀ := by
  constructor
  · intro h
    rw [toricTotalFlipCount_def] at h
    have hex : ∃ α₀ ∈ (Finset.univ : Finset (Fin R)), (cOfSpin (η α₀)).card ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ α : Fin R, (cOfSpin (η α)).card = 0 :=
        Finset.sum_eq_zero fun α hα ↦ hall α hα
      omega
    obtain ⟨α₀, _, hα₀⟩ := hex
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin R))
      (fun α ↦ (cOfSpin (η α)).card) (Finset.mem_univ α₀)
    have hc1 : (cOfSpin (η α₀)).card = 1 := by omega
    have hrest : ∀ α ∈ (Finset.univ : Finset (Fin R)).erase α₀, (cOfSpin (η α)).card = 0 :=
      Finset.sum_eq_zero_iff.mp (by omega)
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hc1
    refine ⟨α₀, e₀, funext fun α ↦ funext fun e ↦ ?_⟩
    rw [toricSingleFlipConfig_apply]
    by_cases hα : α = α₀
    · subst hα
      by_cases he : e = e₀
      · subst he
        simp only [and_self, ↓reduceIte]
        have hmem : e ∈ cOfSpin (η α) := by rw [he₀]; simp
        exact (mem_cOfSpin_iff (η α) e).mp hmem
      · simp only [he, and_false, ↓reduceIte]
        have hnot : e ∉ cOfSpin (η α) := by rw [he₀]; simp [he]
        rw [mem_cOfSpin_iff] at hnot
        exact Bool.eq_true_of_not_eq_false hnot
    · simp only [hα, false_and, ↓reduceIte]
      have hc0 : cOfSpin (η α) = ∅ :=
        Finset.card_eq_zero.mp (hrest α (Finset.mem_erase.mpr ⟨hα, Finset.mem_univ α⟩))
      have hnot : e ∉ cOfSpin (η α) := by rw [hc0]; exact Finset.notMem_empty e
      rw [mem_cOfSpin_iff] at hnot
      exact Bool.eq_true_of_not_eq_false hnot
  · rintro ⟨α₀, e₀, rfl⟩
    exact toricTotalFlipCount_toricSingleFlipConfig α₀ e₀

/-- Injectivity of `(α₀, e₀) ↦ toricSingleFlipConfig α₀ e₀`. -/
theorem toricSingleFlipConfig_injective (L R : ℕ) :
    Function.Injective (fun x : Fin R × ToricEdge L ↦ toricSingleFlipConfig x.1 x.2) := by
  intro ⟨α₁, e₁⟩ ⟨α₂, e₂⟩ h
  have hval := congr_fun (congr_fun h α₁) e₁
  simp only [toricSingleFlipConfig_apply, and_self, ↓reduceIte] at hval
  by_cases h12 : α₁ = α₂ ∧ e₁ = e₂
  · exact Prod.ext h12.1 h12.2
  · simp [h12] at hval

/-- Exact count `2 L² R` of single-spin-flip configurations (SI Eq. S99). -/
theorem card_singleFlipConfigs (L R : ℕ) [NeZero L] :
    (Finset.univ.image (fun x : Fin R × ToricEdge L ↦ toricSingleFlipConfig x.1 x.2)).card =
      2 * L ^ 2 * R := by
  rw [Finset.card_image_of_injective _ (toricSingleFlipConfig_injective L R),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_toricEdge]
  ring

/-- `toricLogicalMatchFactor` evaluates to `1` on `toricGroundConfig`. -/
@[simp]
theorem toricLogicalMatchFactor_toricGroundConfig (L R : ℕ) [NeZero L] [NeZero R] :
    toricLogicalMatchFactor L R (toricGroundConfig L R) = 1 :=
  toricLogicalMatchFactor_true L R

/-- Exact `toricLogicalMatchFactor` for a single-spin-flip configuration when `2 ≤ R`:
`0` iff the flipped edge lies on `logicalZLoop1 L ∪ logicalZLoop2 L`, else `1` (SI Eq. S100). -/
theorem toricLogicalMatchFactor_toricSingleFlipConfig {L R : ℕ} [NeZero L] [NeZero R]
    (hR : 2 ≤ R) (α₀ : Fin R) (e₀ : ToricEdge L) :
    toricLogicalMatchFactor L R (toricSingleFlipConfig α₀ e₀) =
      if e₀ ∈ logicalZLoop1 L ∪ logicalZLoop2 L then 0 else 1 := by
  rw [toricLogicalMatchFactor_eq_ite]
  have hα_ne : α₀ ≠ α₀ + 1 := (fin_add_one_ne_self hR α₀).symm
  by_cases he : e₀ ∈ logicalZLoop1 L ∪ logicalZLoop2 L
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn he).elim,
      ite_eq_right_iff.mpr fun hall ↦ ?_]
    have heq := hall α₀
    simp only [cOfSpin_toricSingleFlipConfig, ↓reduceIte, hα_ne.symm] at heq
    rw [logicalClass_empty, logicalClass_def] at heq
    rcases Finset.mem_union.mp he with he1 | he2
    · have hi1 : ({e₀} : Finset (ToricEdge L)) ∩ logicalZLoop1 L = {e₀} :=
        Finset.singleton_inter_of_mem he1
      have h1 := (Prod.ext_iff.mp heq).1
      rw [hi1, Finset.card_singleton] at h1
      simp [odd_one] at h1
    · have hi2 : ({e₀} : Finset (ToricEdge L)) ∩ logicalZLoop2 L = {e₀} :=
        Finset.singleton_inter_of_mem he2
      have h2 := (Prod.ext_iff.mp heq).2
      rw [hi2, Finset.card_singleton] at h2
      simp [odd_one] at h2
  · rw [ite_eq_right_iff.mpr fun hy ↦ (he hy).elim,
      ite_eq_left_iff.mpr fun hn ↦ (hn fun α ↦ ?_).elim]
    have hnot1 : e₀ ∉ logicalZLoop1 L := fun h ↦ he (Finset.mem_union_left _ h)
    have hnot2 : e₀ ∉ logicalZLoop2 L := fun h ↦ he (Finset.mem_union_right _ h)
    have hsing : logicalClass ({e₀} : Finset (ToricEdge L)) = (false, false) := by
      rw [logicalClass_def, Finset.singleton_inter_of_notMem hnot1,
        Finset.singleton_inter_of_notMem hnot2]
      simp
    simp only [cOfSpin_toricSingleFlipConfig]
    split_ifs <;> simp [hsing]

/-- Exact count `2 L R` of logical-crossing single-flip configurations (SI Eq. S100). -/
theorem card_singleFlipConfigs_crossing (L R : ℕ) [NeZero L] :
    ((Finset.univ : Finset (Fin R × ToricEdge L)).filter
        (fun x ↦ x.2 ∈ logicalZLoop1 L ∪ logicalZLoop2 L)).card = 2 * L * R := by
  have heq : (Finset.univ : Finset (Fin R × ToricEdge L)).filter
      (fun x ↦ x.2 ∈ logicalZLoop1 L ∪ logicalZLoop2 L) =
      (Finset.univ : Finset (Fin R)) ×ˢ (logicalZLoop1 L ∪ logicalZLoop2 L) := by
    ext ⟨α, e⟩; simp
  rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_logicalZLoop1_union_logicalZLoop2]
  ring

/-- Exact count `2 L² R - 2 L R` of non-crossing single-flip configurations (SI Eq. S100). -/
theorem card_singleFlipConfigs_noncrossing (L R : ℕ) [NeZero L] :
    ((Finset.univ : Finset (Fin R × ToricEdge L)).filter
        (fun x ↦ x.2 ∉ logicalZLoop1 L ∪ logicalZLoop2 L)).card = 2 * L ^ 2 * R - 2 * L * R := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ :
    Finset (Fin R × ToricEdge L))) (p := fun x ↦ x.2 ∈ logicalZLoop1 L ∪ logicalZLoop2 L)
  rw [card_singleFlipConfigs_crossing, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    card_toricEdge, mul_comm R (2 * L ^ 2)] at hsum
  omega

/-- Exact 1-flip excitation energy `H(singleFlip) - H(ground) = 2h + 4 log cosh β +
2 log(1 + tanh^(L^2) β)` for `2 ≤ L, 2 ≤ R` (SI Eq. S99). -/
theorem toricReplicaH_singleFlip_sub_ground (L R : ℕ) [NeZero L] [NeZero R] (hL : 2 ≤ L)
    (hR : 2 ≤ R) (β h : ℝ) (α₀ : Fin R) (e₀ : ToricEdge L) :
    toricReplicaH L R β h (toricSingleFlipConfig α₀ e₀) - toricReplicaGroundH L R β h =
      2 * h + 4 * Real.log (Real.cosh β) + 2 * Real.log (1 + Real.tanh β ^ (L ^ 2)) := by
  have hα_ne : α₀ - 1 ≠ α₀ := fin_sub_one_ne_self hR α₀
  have hα_ne' : α₀ ≠ α₀ + 1 := (fin_add_one_ne_self hR α₀).symm
  have hL1 : 1 ≤ L ^ 2 := by
    have : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    nlinarith
  have hterm : ∀ α : Fin R,
      (h * ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (toricGroundConfig L R α e) +
        (1 / 2 : ℝ) * Real.log (Real.cosh β) *
          ∑ p : ToricSite L, plaquetteSpin (toricGroundConfig L R α) p *
            plaquetteSpin (toricGroundConfig L R (α + 1)) p +
        Real.log (1 + Real.tanh β ^ (L ^ 2) *
          if (∀ p : ToricSite L, plaquetteSpin (toricGroundConfig L R α) p =
            plaquetteSpin (toricGroundConfig L R (α + 1)) p)
          then 1 else 0)) -
      (h * ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (toricSingleFlipConfig α₀ e₀ α e) +
        (1 / 2 : ℝ) * Real.log (Real.cosh β) *
          ∑ p : ToricSite L, plaquetteSpin (toricSingleFlipConfig α₀ e₀ α) p *
            plaquetteSpin (toricSingleFlipConfig α₀ e₀ (α + 1)) p +
        Real.log (1 + Real.tanh β ^ (L ^ 2) *
          if (∀ p : ToricSite L, plaquetteSpin (toricSingleFlipConfig α₀ e₀ α) p =
            plaquetteSpin (toricSingleFlipConfig α₀ e₀ (α + 1)) p)
          then 1 else 0)) =
      (if α = α₀ then 2 * h else 0) +
        (if α = α₀ ∨ α = α₀ - 1
         then 2 * Real.log (Real.cosh β) + Real.log (1 + Real.tanh β ^ (L ^ 2))
         else 0) := by
    intro α
    have hmag : ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (toricGroundConfig L R α e) -
        ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (toricSingleFlipConfig α₀ e₀ α e) =
        if α = α₀ then 2 else 0 := by
      rw [sum_isingSpin_eq_sub_card_cOfSpin, sum_isingSpin_eq_sub_card_cOfSpin,
        cOfSpin_toricGroundConfig, cOfSpin_toricSingleFlipConfig, Finset.card_empty]
      split_ifs <;> simp
    have hsd : symmDiff (cOfSpin (toricSingleFlipConfig α₀ e₀ α))
        (cOfSpin (toricSingleFlipConfig α₀ e₀ (α + 1))) =
        if α = α₀ ∨ α = α₀ - 1 then {e₀} else ∅ := by
      have ha1 : α + 1 = α₀ ↔ α = α₀ - 1 := eq_sub_iff_add_eq.symm
      by_cases h1 : α = α₀
      · subst h1
        have hne : α + 1 ≠ α := hα_ne'.symm
        rw [cOfSpin_toricSingleFlipConfig, ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim,
          cOfSpin_toricSingleFlipConfig, ite_eq_right_iff.mpr fun hy ↦ (hne hy).elim,
          ← Finset.bot_eq_empty, symmDiff_bot, ite_eq_left_iff.mpr fun hn ↦ (hn (Or.inl rfl)).elim]
      · by_cases h2 : α = α₀ - 1
        · have h2' : α + 1 = α₀ := ha1.mpr h2
          rw [cOfSpin_toricSingleFlipConfig, ite_eq_right_iff.mpr fun hy ↦ (h1 hy).elim,
            cOfSpin_toricSingleFlipConfig, ite_eq_left_iff.mpr fun hn ↦ (hn h2').elim,
            ← Finset.bot_eq_empty, bot_symmDiff, ite_eq_left_iff.mpr fun hn ↦ (hn (Or.inr h2)).elim]
        · have h2' : α + 1 ≠ α₀ := fun hc ↦ h2 (ha1.mp hc)
          rw [cOfSpin_toricSingleFlipConfig, ite_eq_right_iff.mpr fun hy ↦ (h1 hy).elim,
            cOfSpin_toricSingleFlipConfig, ite_eq_right_iff.mpr fun hy ↦ (h2' hy).elim,
            symmDiff_self, Finset.bot_eq_empty,
            ite_eq_right_iff.mpr fun hy ↦ (not_or.mpr ⟨h1, h2⟩ hy).elim]
    have hplaq_diff : ∑ p : ToricSite L, plaquetteSpin (toricGroundConfig L R α) p *
          plaquetteSpin (toricGroundConfig L R (α + 1)) p -
        ∑ p : ToricSite L, plaquetteSpin (toricSingleFlipConfig α₀ e₀ α) p *
          plaquetteSpin (toricSingleFlipConfig α₀ e₀ (α + 1)) p =
        if α = α₀ ∨ α = α₀ - 1 then 4 else 0 := by
      have hg : (∑ p : ToricSite L, plaquetteSpin (toricGroundConfig L R α) p *
          plaquetteSpin (toricGroundConfig L R (α + 1)) p) = L ^ 2 := by
        have hcb := card_coboundary_symmDiff_cOfSpin (toricGroundConfig L R α)
          (toricGroundConfig L R (α + 1))
        rw [cOfSpin_toricGroundConfig, cOfSpin_toricGroundConfig, symmDiff_self,
          Finset.bot_eq_empty, coboundary_empty, Finset.card_empty] at hcb
        norm_num at hcb
        linarith [hcb]
      have hf : (∑ p : ToricSite L, plaquetteSpin (toricSingleFlipConfig α₀ e₀ α) p *
          plaquetteSpin (toricSingleFlipConfig α₀ e₀ (α + 1)) p) =
          (L ^ 2 : ℝ) - if α = α₀ ∨ α = α₀ - 1 then 4 else 0 := by
        have hcb := card_coboundary_symmDiff_cOfSpin (toricSingleFlipConfig α₀ e₀ α)
          (toricSingleFlipConfig α₀ e₀ (α + 1))
        rw [hsd] at hcb
        split_ifs at hcb ⊢ with hor
        · rw [coboundary_singleton_card hL e₀] at hcb; norm_num at hcb; linarith
        · rw [coboundary_empty, Finset.card_empty] at hcb; norm_num at hcb; linarith
      linarith
    have hcb_iff : (∀ p : ToricSite L, plaquetteSpin (toricSingleFlipConfig α₀ e₀ α) p =
        plaquetteSpin (toricSingleFlipConfig α₀ e₀ (α + 1)) p) ↔ ¬ (α = α₀ ∨ α = α₀ - 1) := by
      rw [← coboundary_cOfSpin_eq_iff, ← coboundary_symmDiff_eq_empty_iff, hsd]
      split_ifs with hor
      · simp [hor, coboundary_singleton_ne_empty hL e₀]
      · simp [hor]
    have hlog_diff : Real.log (1 + Real.tanh β ^ (L ^ 2) *
          if (∀ p : ToricSite L, plaquetteSpin (toricGroundConfig L R α) p =
            plaquetteSpin (toricGroundConfig L R (α + 1)) p)
          then 1 else 0) -
        Real.log (1 + Real.tanh β ^ (L ^ 2) *
          if (∀ p : ToricSite L, plaquetteSpin (toricSingleFlipConfig α₀ e₀ α) p =
            plaquetteSpin (toricSingleFlipConfig α₀ e₀ (α + 1)) p)
          then 1 else 0) =
        if α = α₀ ∨ α = α₀ - 1 then Real.log (1 + Real.tanh β ^ (L ^ 2)) else 0 := by
      have hg_true : ∀ p : ToricSite L, plaquetteSpin (toricGroundConfig L R α) p =
          plaquetteSpin (toricGroundConfig L R (α + 1)) p := fun _ ↦ rfl
      simp only [ite_eq_left_iff.mpr fun hn ↦ (hn hg_true).elim, mul_one, hcb_iff]
      split_ifs <;> simp
    have hcomb : (h * ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (toricGroundConfig L R α e) +
        (1 / 2 : ℝ) * Real.log (Real.cosh β) *
          ∑ p : ToricSite L, plaquetteSpin (toricGroundConfig L R α) p *
            plaquetteSpin (toricGroundConfig L R (α + 1)) p +
        Real.log (1 + Real.tanh β ^ (L ^ 2) *
          if (∀ p : ToricSite L, plaquetteSpin (toricGroundConfig L R α) p =
            plaquetteSpin (toricGroundConfig L R (α + 1)) p)
          then 1 else 0)) -
      (h * ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (toricSingleFlipConfig α₀ e₀ α e) +
        (1 / 2 : ℝ) * Real.log (Real.cosh β) *
          ∑ p : ToricSite L, plaquetteSpin (toricSingleFlipConfig α₀ e₀ α) p *
            plaquetteSpin (toricSingleFlipConfig α₀ e₀ (α + 1)) p +
        Real.log (1 + Real.tanh β ^ (L ^ 2) *
          if (∀ p : ToricSite L, plaquetteSpin (toricSingleFlipConfig α₀ e₀ α) p =
            plaquetteSpin (toricSingleFlipConfig α₀ e₀ (α + 1)) p)
          then 1 else 0)) =
      h * (if α = α₀ then 2 else 0) +
        (1 / 2 : ℝ) * Real.log (Real.cosh β) * (if α = α₀ ∨ α = α₀ - 1 then 4 else 0) +
        (if α = α₀ ∨ α = α₀ - 1 then Real.log (1 + Real.tanh β ^ (L ^ 2)) else 0) := by
      rw [← hmag, ← hplaq_diff, ← hlog_diff]; ring
    rw [hcomb]
    split_ifs <;> ring
  rw [toricReplicaGroundH_def, toricReplicaH_def, toricReplicaH_def, sub_neg_eq_add, neg_add_eq_sub,
    ← Finset.sum_sub_distrib]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ α : Fin R, if α = α₀ then (2 * h : ℝ) else 0) = 2 * h := by simp
  have hs2 : (∑ α : Fin R, if α = α₀ ∨ α = α₀ - 1
      then 2 * Real.log (Real.cosh β) + Real.log (1 + Real.tanh β ^ (L ^ 2)) else 0) =
      4 * Real.log (Real.cosh β) + 2 * Real.log (1 + Real.tanh β ^ (L ^ 2)) := by
    have hsplit : (∑ α : Fin R, if α = α₀ ∨ α = α₀ - 1
        then 2 * Real.log (Real.cosh β) + Real.log (1 + Real.tanh β ^ (L ^ 2)) else 0) =
        ∑ α ∈ ({α₀, α₀ - 1} : Finset (Fin R)),
          (2 * Real.log (Real.cosh β) + Real.log (1 + Real.tanh β ^ (L ^ 2))) := by
      rw [← Finset.sum_filter]
      congr 1; ext α; simp
    rw [hsplit, Finset.sum_const, Finset.card_pair hα_ne.symm]
    norm_num; ring
  rw [hs1, hs2]
  ring

private lemma tendsto_tanh_atTop_local :
    Filter.Tendsto Real.tanh Filter.atTop (nhds 1) := by
  have heq : Real.tanh = fun β : ℝ ↦ (1 - Real.exp (-2 * β)) / (1 + Real.exp (-2 * β)) := by
    ext β
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h1 : Real.exp (-β) * (Real.exp β - Real.exp (-β)) = 1 - Real.exp (-2 * β) := by
      rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ← Real.exp_add]
      congr 2; ring
    have h2 : Real.exp (-β) * (Real.exp β + Real.exp (-β)) = 1 + Real.exp (-2 * β) := by
      rw [mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ← Real.exp_add]
      congr 2; ring
    have hne : Real.exp (-β) ≠ 0 := (Real.exp_pos (-β)).ne'
    calc (Real.exp β - Real.exp (-β)) / 2 / ((Real.exp β + Real.exp (-β)) / 2)
        = (Real.exp (-β) * (Real.exp β - Real.exp (-β))) /
            (Real.exp (-β) * (Real.exp β + Real.exp (-β))) := by
          field_simp [hne]
      _ = (1 - Real.exp (-2 * β)) / (1 + Real.exp (-2 * β)) := by
          rw [h1, h2]
  rw [heq]
  have hmul : Filter.Tendsto (fun β : ℝ ↦ 2 * β) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop (by norm_num)
  have h2 : Filter.Tendsto (fun β : ℝ ↦ Real.exp (-2 * β)) Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).congr fun β ↦ by simp [neg_mul]
  have hd := ((tendsto_const_nhds (x := (1 : ℝ))).sub h2).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add h2) (by norm_num)
  simp only [sub_zero, add_zero, div_one] at hd
  exact hd

private lemma tendsto_exp_mul_inv_cosh_pow_four :
    Filter.Tendsto (fun β : ℝ ↦ Real.exp (4 * β) * (Real.cosh β)⁻¹ ^ 4) Filter.atTop (nhds 16) := by
  have heq : (fun β : ℝ ↦ Real.exp (4 * β) * (Real.cosh β)⁻¹ ^ 4) =
      fun β : ℝ ↦ (2 / (1 + Real.exp (-2 * β))) ^ 4 := by
    ext β
    rw [Real.cosh_eq, inv_div]
    have hexp4 : Real.exp (4 * β) = Real.exp β ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp (-2 * β) = Real.exp (-β) / Real.exp β := by
      rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have hsum : Real.exp β + Real.exp (-β) = Real.exp β * (1 + Real.exp (-2 * β)) := by
      rw [h2]; field_simp [(Real.exp_pos β).ne']
    rw [hexp4, hsum, div_pow, mul_pow]
    have hne : Real.exp β ^ 4 ≠ 0 := pow_ne_zero _ (Real.exp_pos β).ne'
    have hne2 : (1 + Real.exp (-2 * β)) ^ 4 ≠ 0 := by positivity
    field_simp [hne, hne2]
  rw [heq]
  have hmul : Filter.Tendsto (fun β : ℝ ↦ 2 * β) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop (by norm_num)
  have h2 : Filter.Tendsto (fun β : ℝ ↦ Real.exp (-2 * β)) Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).congr fun β ↦ by simp [neg_mul]
  have hlim : Filter.Tendsto (fun β : ℝ ↦ (2 / (1 + Real.exp (-2 * β))) ^ 4)
      Filter.atTop (nhds ((2 / (1 + (0 : ℝ))) ^ 4)) :=
    ((tendsto_const_nhds.div (tendsto_const_nhds.add h2) (by norm_num)).pow 4)
  rw [show (2 / (1 + (0 : ℝ))) ^ 4 = 16 by norm_num] at hlim
  exact hlim

/-- Low-temperature (`β → +∞`) limit `4` of the normalized 1-flip `β`-weight factor
`exp(4β) (cosh β)⁻⁴ (1 + tanh^(L²) β)⁻²` (SI Eq. S99). -/
theorem tendsto_oneFlipBetaFactor_atTop (L : ℕ) :
    Filter.Tendsto
      (fun β : ℝ ↦ Real.exp (4 * β) * ((Real.cosh β)⁻¹ ^ 4 * (1 + Real.tanh β ^ (L ^ 2))⁻¹ ^ 2))
      Filter.atTop (nhds 4) := by
  have htanh : Filter.Tendsto (fun β : ℝ ↦ (1 + Real.tanh β ^ (L ^ 2))⁻¹ ^ 2)
      Filter.atTop (nhds ((1 + (1 : ℝ) ^ (L ^ 2))⁻¹ ^ 2)) :=
    ((tendsto_const_nhds.add (tendsto_tanh_atTop_local.pow (L ^ 2))).inv₀
      (by simp)).pow 2
  have hprod : Filter.Tendsto
      (fun β : ℝ ↦ (Real.exp (4 * β) * (Real.cosh β)⁻¹ ^ 4) * (1 + Real.tanh β ^ (L ^ 2))⁻¹ ^ 2)
      Filter.atTop (nhds (16 * (1 + (1 : ℝ) ^ (L ^ 2))⁻¹ ^ 2)) :=
    tendsto_exp_mul_inv_cosh_pow_four.mul htanh
  have hval : (16 : ℝ) * (1 + (1 : ℝ) ^ (L ^ 2))⁻¹ ^ 2 = 4 := by norm_num
  rw [hval] at hprod
  refine hprod.congr fun β ↦ by ring

/-- Exact `β`-dependent Boltzmann factor of configuration `η` relative to `toricGroundConfig`. -/
def toricBetaWeight (L R : ℕ) [NeZero L] [NeZero R] (β : ℝ)
    (η : Fin R → ToricConfig L) : ℝ :=
  ∏ α : Fin R,
    ((Real.cosh β ^ (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card)⁻¹ *
      ((1 + Real.tanh β ^ (L ^ 2) *
        (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1))) then 1 else 0)) /
        (1 + Real.tanh β ^ (L ^ 2))))

/-- Definitional expansion of `toricBetaWeight`. -/
theorem toricBetaWeight_def (L R : ℕ) [NeZero L] [NeZero R] (β : ℝ)
    (η : Fin R → ToricConfig L) :
    toricBetaWeight L R β η =
      ∏ α : Fin R,
        ((Real.cosh β ^
            (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card)⁻¹ *
          ((1 + Real.tanh β ^ (L ^ 2) *
            (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1))) then 1 else 0)) /
            (1 + Real.tanh β ^ (L ^ 2)))) := by rfl

/-- Nonnegativity of `toricBetaWeight`. -/
theorem toricBetaWeight_nonneg (L R : ℕ) [NeZero L] [NeZero R] (β : ℝ)
    (η : Fin R → ToricConfig L) :
    0 ≤ toricBetaWeight L R β η := by
  have hL1 : 1 ≤ L ^ 2 := by
    have : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    nlinarith
  rw [toricBetaWeight_def]
  refine Finset.prod_nonneg fun α _ ↦ mul_nonneg (by positivity [Real.cosh_pos β]) ?_
  refine div_nonneg ?_ (one_add_tanh_pow_pos hL1 β).le
  split_ifs
  · simpa using (one_add_tanh_pow_pos hL1 β).le
  · norm_num

/-- `toricBetaWeight` equals `1` on `toricGroundConfig`. -/
@[simp]
theorem toricBetaWeight_toricGroundConfig (L R : ℕ) [NeZero L] [NeZero R] (β : ℝ) :
    toricBetaWeight L R β (toricGroundConfig L R) = 1 := by
  have hL1 : 1 ≤ L ^ 2 := by
    have : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    nlinarith
  rw [toricBetaWeight_def]
  refine Finset.prod_eq_one fun α _ ↦ ?_
  simp [div_self (one_add_tanh_pow_pos hL1 β).ne']

/-- Exact `toricBetaWeight` on any single-flip configuration for `2 ≤ L, 2 ≤ R`. -/
theorem toricBetaWeight_toricSingleFlipConfig (L R : ℕ) [NeZero L] [NeZero R] (hL : 2 ≤ L)
    (hR : 2 ≤ R) (β : ℝ) (α₀ : Fin R) (e₀ : ToricEdge L) :
    toricBetaWeight L R β (toricSingleFlipConfig α₀ e₀) =
      (Real.cosh β)⁻¹ ^ 4 * (1 + Real.tanh β ^ (L ^ 2))⁻¹ ^ 2 := by
  have hL1 : 1 ≤ L ^ 2 := by nlinarith
  have hsub : Real.exp (-(toricReplicaH L R β 0 (toricSingleFlipConfig α₀ e₀) -
      toricReplicaGroundH L R β 0)) =
      (Real.cosh β)⁻¹ ^ 4 * (1 + Real.tanh β ^ (L ^ 2))⁻¹ ^ 2 := by
    rw [toricReplicaH_singleFlip_sub_ground L R hL hR β 0 α₀ e₀, mul_zero, zero_add, neg_add,
      Real.exp_add, ← neg_mul, ← neg_mul, show -(4 : ℝ) * Real.log (Real.cosh β) =
        ((4 : ℕ) : ℝ) * (-Real.log (Real.cosh β)) by push_cast; ring, Real.exp_nat_mul,
      Real.exp_neg, Real.exp_log (Real.cosh_pos β), show -(2 : ℝ) *
        Real.log (1 + Real.tanh β ^ (L ^ 2)) = ((2 : ℕ) : ℝ) *
        (-Real.log (1 + Real.tanh β ^ (L ^ 2))) by push_cast; ring, Real.exp_nat_mul, Real.exp_neg,
      Real.exp_log (one_add_tanh_pow_pos hL1 β)]
  have hexp_ground : Real.exp (-toricReplicaGroundH L R β 0) =
      Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) * (1 + Real.tanh β ^ (L ^ 2)) ^ R := by
    rw [toricReplicaGroundH_def, exp_neg_toricReplicaH_eq]
    have hprod1 : (∏ α : Fin R, (Real.exp (0 * ∑ e : ToricEdge L,
        ProbabilityTheory.isingSpin (toricGroundConfig L R α e)) *
        (Real.cosh β ^ (coboundary (symmDiff (cOfSpin (toricGroundConfig L R α))
          (cOfSpin (toricGroundConfig L R (α + 1))))).card)⁻¹ *
        ((1 + Real.tanh β ^ (L ^ 2) * (if coboundary (cOfSpin (toricGroundConfig L R α)) =
          coboundary (cOfSpin (toricGroundConfig L R (α + 1))) then 1 else 0)) /
          (1 + Real.tanh β ^ (L ^ 2))))) = 1 :=
      Finset.prod_eq_one fun α _ ↦ by
        simp [div_self (one_add_tanh_pow_pos hL1 β).ne']
    rw [hprod1, mul_one]
  have hexp_flip : Real.exp (-toricReplicaH L R β 0 (toricSingleFlipConfig α₀ e₀)) =
      Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) * (1 + Real.tanh β ^ (L ^ 2)) ^ R *
        toricBetaWeight L R β (toricSingleFlipConfig α₀ e₀) := by
    rw [exp_neg_toricReplicaH_eq, toricBetaWeight_def]
    congr 1
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    simp
  have hne1 : Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) ≠ 0 :=
    (pow_pos (Real.sqrt_pos.mpr (Real.cosh_pos β)) _).ne'
  have hne2 : (1 + Real.tanh β ^ (L ^ 2)) ^ R ≠ 0 :=
    (pow_pos (one_add_tanh_pow_pos hL1 β) _).ne'
  rw [← hsub, show -(toricReplicaH L R β 0 (toricSingleFlipConfig α₀ e₀) -
      toricReplicaGroundH L R β 0) =
      (-toricReplicaH L R β 0 (toricSingleFlipConfig α₀ e₀)) -
        (-toricReplicaGroundH L R β 0) by ring, Real.exp_sub, hexp_flip, hexp_ground]
  field_simp [hne1, hne2]

/-- Exact ground-normalized Boltzmann weight `exp(-(H(η) - H_ground)) = βWeight(η) * u^k(η)`
where `u = exp(-2h)` and `k(η) = toricTotalFlipCount η`. -/
theorem exp_neg_toricReplicaH_sub_ground_eq (L R : ℕ) [NeZero L] [NeZero R] (β h : ℝ)
    (η : Fin R → ToricConfig L) :
    Real.exp (-(toricReplicaH L R β h η - toricReplicaGroundH L R β h)) =
      toricBetaWeight L R β η * Real.exp (-2 * h) ^ toricTotalFlipCount η := by
  have hL1 : 1 ≤ L ^ 2 := by
    have : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    nlinarith
  have hne1 : Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) ≠ 0 :=
    (pow_pos (Real.sqrt_pos.mpr (Real.cosh_pos β)) _).ne'
  have hne2 : (1 + Real.tanh β ^ (L ^ 2)) ^ R ≠ 0 :=
    (pow_pos (one_add_tanh_pow_pos hL1 β) _).ne'
  have hexp_ground : Real.exp (-toricReplicaGroundH L R β h) =
      Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) * (1 + Real.tanh β ^ (L ^ 2)) ^ R *
        Real.exp (2 * (L ^ 2 : ℝ) * R * h) := by
    rw [toricReplicaGroundH_def, exp_neg_toricReplicaH_eq]
    congr 1
    have hmag : ∀ α : Fin R, Real.exp (h * ∑ e : ToricEdge L,
        ProbabilityTheory.isingSpin (toricGroundConfig L R α e)) *
        (Real.cosh β ^ (coboundary (symmDiff (cOfSpin (toricGroundConfig L R α))
          (cOfSpin (toricGroundConfig L R (α + 1))))).card)⁻¹ *
        ((1 + Real.tanh β ^ (L ^ 2) * (if coboundary (cOfSpin (toricGroundConfig L R α)) =
          coboundary (cOfSpin (toricGroundConfig L R (α + 1))) then 1 else 0)) /
          (1 + Real.tanh β ^ (L ^ 2))) = Real.exp (h * (2 * (L ^ 2 : ℝ))) := fun α ↦ by
      simp only [toricGroundConfig_apply, ProbabilityTheory.isingSpin_true, Finset.sum_const,
        Finset.card_univ, card_toricEdge, cOfSpin_toricGroundConfig, symmDiff_self,
        Finset.bot_eq_empty, coboundary_empty, Finset.card_empty, pow_zero, inv_one, mul_one,
        ↓reduceIte, div_self (one_add_tanh_pow_pos hL1 β).ne', nsmul_eq_mul]
      push_cast; ring
    simp_rw [hmag, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    congr 1; ring
  have hexp_eta : Real.exp (-toricReplicaH L R β h η) =
      Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) * (1 + Real.tanh β ^ (L ^ 2)) ^ R *
        Real.exp (2 * (L ^ 2 : ℝ) * R * h) *
        (toricBetaWeight L R β η * Real.exp (-2 * h) ^ toricTotalFlipCount η) := by
    rw [exp_neg_toricReplicaH_eq, toricBetaWeight_def]
    have hsplit : (∏ α : Fin R,
        (Real.exp (h * ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) *
          (Real.cosh β ^ (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card)⁻¹ *
          ((1 + Real.tanh β ^ (L ^ 2) *
            (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1))) then 1 else 0)) /
            (1 + Real.tanh β ^ (L ^ 2))))) =
        (∏ α : Fin R, Real.exp (h * ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e))) *
          ∏ α : Fin R, ((Real.cosh β ^
            (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card)⁻¹ *
            ((1 + Real.tanh β ^ (L ^ 2) *
              (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1)))
                then 1 else 0)) /
              (1 + Real.tanh β ^ (L ^ 2)))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ ↦ by ring
    have hexp_h : (∏ α : Fin R, Real.exp (h * ∑ e : ToricEdge L,
        ProbabilityTheory.isingSpin (η α e))) =
        Real.exp (2 * (L ^ 2 : ℝ) * R * h) * Real.exp (-2 * h) ^ toricTotalFlipCount η := by
      rw [← Real.exp_sum, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      simp_rw [sum_isingSpin_eq_sub_card_cOfSpin, mul_sub, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [show (∑ α : Fin R, h * (2 * ((cOfSpin (η α)).card : ℝ))) =
          (h * 2) * ∑ α : Fin R, ((cOfSpin (η α)).card : ℝ) by
        simp_rw [← mul_assoc, ← Finset.mul_sum]]
      rw [← Nat.cast_sum, ← toricTotalFlipCount_def]
      ring
    rw [hsplit, hexp_h]
    ring
  rw [show -(toricReplicaH L R β h η - toricReplicaGroundH L R β h) =
      (-toricReplicaH L R β h η) - (-toricReplicaGroundH L R β h) by ring,
    Real.exp_sub, hexp_eta, hexp_ground]
  have hexp_pos : 0 < Real.exp (2 * (L ^ 2 : ℝ) * R * h) := Real.exp_pos _
  field_simp [hne1, hne2, hexp_pos.ne']

/-- Ground-normalized replica partition function as a polynomial in `u = e^{-2h}` (SI Eq. S99). -/
def toricNormZ (L R : ℕ) [NeZero L] [NeZero R] (β u : ℝ) : ℝ :=
  ∑ η : Fin R → ToricConfig L, toricBetaWeight L R β η * u ^ toricTotalFlipCount η

/-- Definitional expansion of `toricNormZ`. -/
theorem toricNormZ_def (L R : ℕ) [NeZero L] [NeZero R] (β u : ℝ) :
    toricNormZ L R β u =
      ∑ η : Fin R → ToricConfig L, toricBetaWeight L R β η * u ^ toricTotalFlipCount η := by rfl

/-- Ground-normalized logical-matching replica partition function as a polynomial in
`u = e^{-2h}` (SI Eq. S100). -/
def toricNormZMatch (L R : ℕ) [NeZero L] [NeZero R] (β u : ℝ) : ℝ :=
  ∑ η : Fin R → ToricConfig L,
    toricBetaWeight L R β η * u ^ toricTotalFlipCount η * toricLogicalMatchFactor L R η

/-- Definitional expansion of `toricNormZMatch`. -/
theorem toricNormZMatch_def (L R : ℕ) [NeZero L] [NeZero R] (β u : ℝ) :
    toricNormZMatch L R β u =
      ∑ η : Fin R → ToricConfig L,
        toricBetaWeight L R β η * u ^ toricTotalFlipCount η * toricLogicalMatchFactor L R η := by
  rfl

/-- At `u = 0`, `toricNormZ L R β 0 = 1`. -/
@[simp]
theorem toricNormZ_zero (L R : ℕ) [NeZero L] [NeZero R] (β : ℝ) :
    toricNormZ L R β 0 = 1 := by
  rw [toricNormZ_def, Finset.sum_eq_single (toricGroundConfig L R)]
  · simp
  · intro η _ hη
    have hne0 : toricTotalFlipCount η ≠ 0 := mt (toricTotalFlipCount_eq_zero_iff η).mp hη
    simp [zero_pow hne0]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- At `u = 0`, `toricNormZMatch L R β 0 = 1`. -/
@[simp]
theorem toricNormZMatch_zero (L R : ℕ) [NeZero L] [NeZero R] (β : ℝ) :
    toricNormZMatch L R β 0 = 1 := by
  rw [toricNormZMatch_def, Finset.sum_eq_single (toricGroundConfig L R)]
  · simp
  · intro η _ hη
    have hne0 : toricTotalFlipCount η ≠ 0 := mt (toricTotalFlipCount_eq_zero_iff η).mp hη
    simp [zero_pow hne0]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Strict positivity of `toricNormZ` for `0 ≤ u`. -/
theorem toricNormZ_pos_of_nonneg (L R : ℕ) [NeZero L] [NeZero R] (β : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 < toricNormZ L R β u := by
  rw [toricNormZ_def]
  refine Finset.sum_pos' (fun η _ ↦ mul_nonneg (toricBetaWeight_nonneg L R β η)
      (pow_nonneg hu _)) ⟨toricGroundConfig L R, Finset.mem_univ _, by simp⟩

/-- Strict positivity of `toricNormZMatch` for `0 ≤ u`. -/
theorem toricNormZMatch_pos_of_nonneg (L R : ℕ) [NeZero L] [NeZero R] (β : ℝ) {u : ℝ}
    (hu : 0 ≤ u) :
    0 < toricNormZMatch L R β u := by
  rw [toricNormZMatch_def]
  refine Finset.sum_pos' (fun η _ ↦ mul_nonneg
      (mul_nonneg (toricBetaWeight_nonneg L R β η) (pow_nonneg hu _))
      (toricLogicalMatchFactor_nonneg L R η)) ⟨toricGroundConfig L R, Finset.mem_univ _, by simp⟩

/-- Identity `exp(-2 * toricReplicaField (u / (1 + u))) = u` for `0 < u`. -/
theorem toricReplicaField_div_one_add {u : ℝ} (hu : 0 < u) :
    Real.exp (-2 * toricReplicaField (u / (1 + u))) = u := by
  have hu1 : 0 < 1 + u := by positivity
  have h1p : 1 - u / (1 + u) = 1 / (1 + u) := by field_simp [hu1.ne']; ring
  rw [toricReplicaField_def, h1p, div_div_div_cancel_right₀ hu1.ne',
    show -2 * ((1 / 2 : ℝ) * Real.log (1 / u)) = -Real.log (1 / u) by ring,
    one_div, Real.log_inv, neg_neg, Real.exp_log hu]

/-- Exact equality between `toricRenyiAqecRelEnt` at `p = u / (1 + u)` (`0 < u`) and the
normalized polynomial quotient `(1 - R)⁻¹ log (toricNormZMatch / toricNormZ)`. -/
theorem toricRenyiAqecRelEnt_eq_normZ (L R : ℕ) [NeZero L] [NeZero R] (hL : 2 ≤ L) (β : ℝ)
    {u : ℝ} (hu : 0 < u) :
    toricRenyiAqecRelEnt L R hL β (u / (1 + u))
        (div_nonneg hu.le (by linarith)) ((div_le_one (by linarith)).mpr (by linarith)) =
      (1 - (R : ℝ))⁻¹ * Real.log (toricNormZMatch L R β u / toricNormZ L R β u) := by
  have hp0 : 0 < u / (1 + u) := div_pos hu (by linarith)
  have hp1 : u / (1 + u) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rw [toricRenyiAqecRelEnt_eq_log_expect L R hL β _ hp0 hp1, toricReplicaExpect_def,
    toricReplicaZ_def, toricNormZMatch_def, toricNormZ_def]
  have hground_pos : 0 < Real.exp (-toricReplicaGroundH L R β
      (toricReplicaField (u / (1 + u)))) := Real.exp_pos _
  have hterm : ∀ η : Fin R → ToricConfig L,
      Real.exp (-toricReplicaH L R β (toricReplicaField (u / (1 + u))) η) =
        Real.exp (-toricReplicaGroundH L R β (toricReplicaField (u / (1 + u)))) *
          (toricBetaWeight L R β η * u ^ toricTotalFlipCount η) := fun η ↦ by
    have hsub := exp_neg_toricReplicaH_sub_ground_eq L R β (toricReplicaField (u / (1 + u))) η
    rw [toricReplicaField_div_one_add hu] at hsub
    rw [← hsub, ← Real.exp_add]
    congr 1; ring
  simp_rw [hterm, mul_assoc, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hground_pos.ne']

private lemma hasDerivAt_const_mul_pow_zero (c : ℝ) (k : ℕ) :
    HasDerivAt (fun u : ℝ ↦ c * u ^ k) (if k = 1 then c else 0) 0 := by
  rcases k with _ | _ | m
  · simpa using hasDerivAt_const (0 : ℝ) (c * 1)
  · simpa using (hasDerivAt_id' (0 : ℝ)).const_mul c
  · have h := ((hasDerivAt_id' (0 : ℝ)).pow (m + 2)).const_mul c
    simpa [Nat.succ_eq_add_one] using h

/-- Exact `u`-derivative of `toricNormZ L R β` at `u = 0` (SI Eq. S99). -/
theorem hasDerivAt_toricNormZ_zero (L R : ℕ) [NeZero L] [NeZero R] (hL : 2 ≤ L) (hR : 2 ≤ R)
    (β : ℝ) :
    HasDerivAt (toricNormZ L R β)
      ((2 * (L : ℝ) ^ 2 * R) * (Real.cosh β)⁻¹ ^ 4 * (1 + Real.tanh β ^ (L ^ 2))⁻¹ ^ 2) 0 := by
  rw [show toricNormZ L R β = fun u : ℝ ↦
      ∑ η : Fin R → ToricConfig L, toricBetaWeight L R β η * u ^ toricTotalFlipCount η from
    funext (toricNormZ_def L R β)]
  refine (HasDerivAt.fun_sum fun η _ ↦
    hasDerivAt_const_mul_pow_zero (toricBetaWeight L R β η) (toricTotalFlipCount η)).congr_deriv ?_
  have h1 : ∀ η : Fin R → ToricConfig L,
      (if toricTotalFlipCount η = 1 then toricBetaWeight L R β η else 0) =
      if η ∈ Finset.univ.image (fun x : Fin R × ToricEdge L ↦ toricSingleFlipConfig x.1 x.2)
      then (Real.cosh β)⁻¹ ^ 4 * (1 + Real.tanh β ^ (L ^ 2))⁻¹ ^ 2 else 0 := fun η ↦ by
    by_cases hk : toricTotalFlipCount η = 1
    · obtain ⟨α₀, e₀, rfl⟩ := (toricTotalFlipCount_eq_one_iff η).mp hk
      have hmem : toricSingleFlipConfig α₀ e₀ ∈ Finset.univ.image
          (fun x : Fin R × ToricEdge L ↦ toricSingleFlipConfig x.1 x.2) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ (α₀, e₀))
      simp [hk, hmem, toricBetaWeight_toricSingleFlipConfig L R hL hR β α₀ e₀]
    · have hnotmem : η ∉ Finset.univ.image
          (fun x : Fin R × ToricEdge L ↦ toricSingleFlipConfig x.1 x.2) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro ⟨α₀, e₀⟩ heq
        exact hk (heq ▸ toricTotalFlipCount_toricSingleFlipConfig α₀ e₀)
      rw [ite_eq_right_iff.mpr fun hy ↦ (hk hy).elim,
        ite_eq_right_iff.mpr fun hy ↦ (hnotmem hy).elim]
  simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    card_singleFlipConfigs L R, nsmul_eq_mul]
  push_cast; ring

/-- Exact `u`-derivative of `toricNormZMatch L R β` at `u = 0` (SI Eq. S100). -/
theorem hasDerivAt_toricNormZMatch_zero (L R : ℕ) [NeZero L] [NeZero R] (hL : 2 ≤ L)
    (hR : 2 ≤ R) (β : ℝ) :
    HasDerivAt (toricNormZMatch L R β)
      ((2 * (L : ℝ) ^ 2 * R - 2 * (L : ℝ) * R) *
        (Real.cosh β)⁻¹ ^ 4 * (1 + Real.tanh β ^ (L ^ 2))⁻¹ ^ 2) 0 := by
  rw [show toricNormZMatch L R β = fun u : ℝ ↦ ∑ η : Fin R → ToricConfig L,
      (toricBetaWeight L R β η * toricLogicalMatchFactor L R η) * u ^ toricTotalFlipCount η from
    funext fun u ↦ by rw [toricNormZMatch_def]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine (HasDerivAt.fun_sum fun η _ ↦ hasDerivAt_const_mul_pow_zero _ _).congr_deriv ?_
  have h1 : ∀ η : Fin R → ToricConfig L,
      (if toricTotalFlipCount η = 1
        then toricBetaWeight L R β η * toricLogicalMatchFactor L R η else 0) =
      if η ∈ (Finset.univ.filter (fun x : Fin R × ToricEdge L ↦
          x.2 ∉ logicalZLoop1 L ∪ logicalZLoop2 L)).image
          (fun x ↦ toricSingleFlipConfig x.1 x.2)
      then (Real.cosh β)⁻¹ ^ 4 * (1 + Real.tanh β ^ (L ^ 2))⁻¹ ^ 2 else 0 := fun η ↦ by
    by_cases hk : toricTotalFlipCount η = 1
    · obtain ⟨α₀, e₀, rfl⟩ := (toricTotalFlipCount_eq_one_iff η).mp hk
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hk).elim,
        toricBetaWeight_toricSingleFlipConfig L R hL hR β α₀ e₀,
        toricLogicalMatchFactor_toricSingleFlipConfig hR α₀ e₀]
      by_cases he : e₀ ∈ logicalZLoop1 L ∪ logicalZLoop2 L
      · have hnot : toricSingleFlipConfig α₀ e₀ ∉ (Finset.univ.filter
            (fun x : Fin R × ToricEdge L ↦ x.2 ∉ logicalZLoop1 L ∪ logicalZLoop2 L)).image
            (fun x ↦ toricSingleFlipConfig x.1 x.2) := by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
          intro ⟨α₁, e₁⟩ ⟨hnot1, heq⟩
          have hinj := @toricSingleFlipConfig_injective L R (α₁, e₁) (α₀, e₀) heq
          exact hnot1 ((Prod.mk.inj hinj).2 ▸ he)
        rw [ite_eq_left_iff.mpr fun hn ↦ (hn he).elim, mul_zero,
          ite_eq_right_iff.mpr fun hy ↦ (hnot hy).elim]
      · have hmem : toricSingleFlipConfig α₀ e₀ ∈ (Finset.univ.filter
            (fun x : Fin R × ToricEdge L ↦ x.2 ∉ logicalZLoop1 L ∪ logicalZLoop2 L)).image
            (fun x ↦ toricSingleFlipConfig x.1 x.2) :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (α₀, e₀), he⟩)
        rw [ite_eq_right_iff.mpr fun hy ↦ (he hy).elim, mul_one,
          ite_eq_left_iff.mpr fun hn ↦ (hn hmem).elim]
    · have hnot : η ∉ (Finset.univ.filter
          (fun x : Fin R × ToricEdge L ↦ x.2 ∉ logicalZLoop1 L ∪ logicalZLoop2 L)).image
          (fun x ↦ toricSingleFlipConfig x.1 x.2) := by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
        intro ⟨α₁, e₁⟩ ⟨_, heq⟩
        exact hk (heq ▸ toricTotalFlipCount_toricSingleFlipConfig α₁ e₁)
      rw [ite_eq_right_iff.mpr fun hy ↦ (hk hy).elim,
        ite_eq_right_iff.mpr fun hy ↦ (hnot hy).elim]
  simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.card_image_of_injective _ (toricSingleFlipConfig_injective L R),
    card_singleFlipConfigs_noncrossing L R, nsmul_eq_mul]
  have hle : 2 * L * R ≤ 2 * L ^ 2 * R :=
    Nat.mul_le_mul_right R (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by norm_num) L))
  rw [Nat.cast_sub hle]
  push_cast; ring

/-- Exact `u = e^{-2h} → 0⁺` derivative of the Rényi AQEC relative entropy (SI Eq. S105). -/
theorem hasDerivAt_toricRenyiRelEnt_u_zero (L R : ℕ) [NeZero L] [NeZero R] (hL : 2 ≤ L)
    (hR : 2 ≤ R) (β : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ (1 - (R : ℝ))⁻¹ * Real.log (toricNormZMatch L R β u / toricNormZ L R β u))
      ((2 * (L : ℝ) * R / ((R : ℝ) - 1)) * (Real.cosh β)⁻¹ ^ 4 *
        (1 + Real.tanh β ^ (L ^ 2))⁻¹ ^ 2) 0 := by
  have hZ := hasDerivAt_toricNormZ_zero L R hL hR β
  have hZM := hasDerivAt_toricNormZMatch_zero L R hL hR β
  have hdiv := hZM.div hZ (by simp)
  have hlog := hdiv.log (by simp)
  refine (hlog.const_mul (1 - (R : ℝ))⁻¹).congr_deriv ?_
  have hR_ne : (R : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  simp only [Pi.div_apply, toricNormZ_zero, toricNormZMatch_zero, div_one, one_pow, mul_one,
    one_mul]
  rw [show (1 - (R : ℝ)) = -((R : ℝ) - 1) by ring, inv_neg]
  field_simp [hR_ne]
  ring

/-- Multiplying the `u = 0` derivative by `e^{4β}` converges as `β → +∞` to
`8 L R / (R - 1)` (SI Eqs. S102, S105). -/
theorem tendsto_exp_mul_deriv_u_zero_atTop (L R : ℕ) (_hR : 2 ≤ R) :
    Filter.Tendsto
      (fun β : ℝ ↦ Real.exp (4 * β) *
        ((2 * (L : ℝ) * R / ((R : ℝ) - 1)) * (Real.cosh β)⁻¹ ^ 4 *
          (1 + Real.tanh β ^ (L ^ 2))⁻¹ ^ 2))
      Filter.atTop (nhds (8 * (L : ℝ) * R / ((R : ℝ) - 1))) := by
  have hlim := (tendsto_oneFlipBetaFactor_atTop L).const_mul (2 * (L : ℝ) * R / ((R : ℝ) - 1))
  have hval : (2 * (L : ℝ) * R / ((R : ℝ) - 1)) * 4 = 8 * (L : ℝ) * R / ((R : ℝ) - 1) := by ring
  rw [hval] at hlim
  refine hlim.congr fun β ↦ by ring

/-- Divergence of the `u = 0` derivative to `+∞` as `L → ∞` for fixed `β` and `2 ≤ R`
(SI Eq. S105). -/
theorem tendsto_deriv_u_zero_atTop_L (R : ℕ) (hR : 2 ≤ R) (β : ℝ) :
    Filter.Tendsto
      (fun L : ℕ ↦ (2 * (L : ℝ) * R / ((R : ℝ) - 1)) * (Real.cosh β)⁻¹ ^ 4 *
        (1 + Real.tanh β ^ (L ^ 2))⁻¹ ^ 2)
      Filter.atTop Filter.atTop := by
  have hR_pos : 0 < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hc_pos : 0 < (2 * (R : ℝ) / ((R : ℝ) - 1)) * (Real.cosh β)⁻¹ ^ 4 := by
    have hR0 : (0 : ℝ) < R := by positivity
    positivity [Real.cosh_pos β]
  have h1 : Filter.Tendsto (fun L : ℕ ↦ (L : ℝ) *
      ((2 * (R : ℝ) / ((R : ℝ) - 1)) * (Real.cosh β)⁻¹ ^ 4)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hc_pos
  have hpow : Filter.Tendsto (fun L : ℕ ↦ Real.tanh β ^ (L ^ 2)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_tanh_lt_one β)).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦
        ha.trans (Nat.le_self_pow (by norm_num) a)⟩)
  have h2 : Filter.Tendsto (fun L : ℕ ↦ (1 + Real.tanh β ^ (L ^ 2))⁻¹ ^ 2)
      Filter.atTop (nhds (1 : ℝ)) := by
    have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).add hpow).inv₀ (by norm_num)).pow 2
    simp only [add_zero, inv_one, one_pow] at hlim
    exact hlim
  have hmul := h1.atTop_mul_pos (by norm_num) h2
  refine hmul.congr fun L ↦ by ring

end Papers.arxiv_2312_16991
