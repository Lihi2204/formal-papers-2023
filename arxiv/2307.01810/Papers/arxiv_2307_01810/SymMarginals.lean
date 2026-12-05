module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac M. Sonin, "Symmetric Case of Locks,
   Bombs and Testing Model", arXiv:2307.01810 (v1), https://arxiv.org/abs/2307.01810. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01810.SymPrelims

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Symmetric LBT Model: Coordinate Marginals and Lemma 1(d)

This module formalizes the $(n - 1)$-box coordinate reduction formulas (`(\ref{PC2})`) and
part (d) of Lemma 1 (`\label{Lem1}`, `\ref{alx}`) for the symmetric Locks, Bombs, and Testing
(`S-LBT`) model of Isaac M. Sonin (`arXiv:2307.01810v1`, Sections 3.1–3.2 and Appendix
Section 6.2):

- **Single-signal $(n - 1)$-box reduction**: $P(T_i = 0, S = s)$ expressed through $g_{n-1,k}$
  (`symJoint_lockFalse_signal`).
- **Joint coordinate-count marginals (`\ref{PC2}`)**:
  $P(T_i = 0, S_i = 0, N = x) = \frac{n - k}{n} b \, g_{n - 1, k}(x - 1)$
  (`symJoint_lockFalse_signalFalse_minusCount`),
  $P(T_i = 0, S_i = 1, N = x) = \frac{n - k}{n} (1 - b) \, g_{n - 1, k}(x)$
  (`symJoint_lockFalse_signalTrue_minusCount`),
  $P(S_i = 0, N = x) = g_{n, k}(x) \frac{x}{n}$ (`symJoint_signalCoord_minusCount_false`), and
  $P(S_i = 1, N = x) = g_{n, k}(x) \frac{n - x}{n}$ (`symJoint_signalCoord_minusCount_true`).
- **Lemma 1(d) (`\ref{alx}`)**: posterior unlocked-site probabilities depend on $s$ only
  through $(s_i, N(s))$ (`lem1_posteriorUnlocked_false`, `lem1_posteriorUnlocked_true`,
  `lem1_posteriorUnlocked_eq_coord`, plus boundary cases $N(s) = 0$ and $N(s) = n$).

## Main declarations

- `Papers.arxiv_2307_01810.symJoint_lockFalse_signal`.
- `Papers.arxiv_2307_01810.symJoint_lockFalse_signalFalse_minusCount`,
  `Papers.arxiv_2307_01810.symJoint_lockFalse_signalTrue_minusCount`,
  `Papers.arxiv_2307_01810.symJoint_signalCoord_minusCount_false`,
  `Papers.arxiv_2307_01810.symJoint_signalCoord_minusCount_true`.
- `Papers.arxiv_2307_01810.lem1_posteriorUnlocked_false`,
  `Papers.arxiv_2307_01810.lem1_posteriorUnlocked_true`,
  `Papers.arxiv_2307_01810.lem1_posteriorUnlocked_eq_coord`,
  `Papers.arxiv_2307_01810.posteriorUnlocked_uniform_eq_zero_or_n`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.01810v1`):

- Lemma 1(d): `lem1_posteriorUnlocked_eq_coord`,
  `lem1_posteriorUnlocked_false`, `lem1_posteriorUnlocked_true`.
- Proof of Lemma 1(d) & Lemma 2(b) (`\label{PC2}`, Section 6.2):
  `symJoint_lockFalse_signal`, `symJoint_lockFalse_signalFalse_minusCount`,
  `symJoint_lockFalse_signalTrue_minusCount`, `symJoint_signalCoord_minusCount_false`,
  `symJoint_signalCoord_minusCount_true`.

## Formalization Notes

None for the results in this module.
-/

public section

open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2307_01810

section ReductionHelpers

private def insertBool {m : ℕ} (i : Fin (m + 1)) (b₀ : Bool) (v : Fin m → Bool) :
    Fin (m + 1) → Bool :=
  Fin.insertNth (α := fun _ ↦ Bool) i b₀ v

@[simp]
private lemma insertBool_apply_self {m : ℕ} (i : Fin (m + 1)) (b₀ : Bool) (v : Fin m → Bool) :
    insertBool i b₀ v i = b₀ :=
  Fin.insertNth_apply_same (α := fun _ ↦ Bool) i b₀ v

@[simp]
private lemma insertBool_apply_succAbove {m : ℕ} (i : Fin (m + 1)) (b₀ : Bool)
    (v : Fin m → Bool) (j : Fin m) : insertBool i b₀ v (i.succAbove j) = v j :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) i b₀ v j

private def dropUnlockedEquiv {m k : ℕ} (i : Fin (m + 1)) :
    {γ : LockConfig (m + 1) k // γ.1 i = false} ≃ LockConfig m k where
  toFun γ := ⟨fun j ↦ γ.1.1 (i.succAbove j), by
    have hbij : (Finset.univ.filter fun j : Fin m ↦ γ.1.1 (i.succAbove j) = true).map
          i.succAboveEmb =
        (Finset.univ.filter fun r : Fin (m + 1) ↦ γ.1.1 r = true) := by
      ext r
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.coe_succAboveEmb]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hr
        have hne : r ≠ i := fun h ↦ by subst h; simp [γ.2] at hr
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨j, hr, rfl⟩
    rw [← Finset.card_map i.succAboveEmb, hbij, γ.1.2]⟩
  invFun γ' := ⟨⟨insertBool i false γ'.1, by
    have hbij : (Finset.univ.filter fun r : Fin (m + 1) ↦ insertBool i false γ'.1 r = true) =
        (Finset.univ.filter fun j : Fin m ↦ γ'.1 j = true).map i.succAboveEmb := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.coe_succAboveEmb]
      constructor
      · intro hr
        have hne : r ≠ i := fun h ↦ by subst h; simp at hr
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨j, by simpa using hr, rfl⟩
      · rintro ⟨j, hj, rfl⟩; simpa using hj
    rw [hbij, Finset.card_map, γ'.2]⟩, by simp⟩
  left_inv γ := by
    ext r
    rcases eq_or_ne r i with rfl | hne
    · simp [γ.2]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simp
  right_inv γ' := by ext j; simp

private def dropSignalEquiv {m : ℕ} (i : Fin (m + 1)) (b₀ : Bool) :
    {s : Signal (m + 1) // s i = b₀} ≃ Signal m where
  toFun s j := s.1 (i.succAbove j)
  invFun s' := ⟨insertBool i b₀ s', by simp⟩
  left_inv s := by
    ext r
    rcases eq_or_ne r i with rfl | hne
    · simp [s.2]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simp
  right_inv s' := by ext j; simp

private lemma minusCount_insertBool_false {m : ℕ} (i : Fin (m + 1)) (s' : Signal m) :
    minusCount (insertBool i false s') = minusCount s' + 1 := by
  rw [minusCount_def, minusCount_def]
  have hbij : (Finset.univ.filter fun r : Fin (m + 1) ↦ insertBool i false s' r = false) =
      insert i ((Finset.univ.filter fun j : Fin m ↦ s' j = false).map i.succAboveEmb) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      Fin.coe_succAboveEmb]
    constructor
    · intro hr
      rcases eq_or_ne r i with rfl | hne
      · exact Or.inl rfl
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        exact Or.inr ⟨j, by simpa using hr, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · simp
      · simpa using hj
  have hnot : i ∉ (Finset.univ.filter fun j : Fin m ↦ s' j = false).map i.succAboveEmb := by
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.coe_succAboveEmb, not_exists, not_and]
    intro j _; exact i.succAbove_ne j
  rw [hbij, Finset.card_insert_of_notMem hnot, Finset.card_map, add_comm]

private lemma minusCount_insertBool_true {m : ℕ} (i : Fin (m + 1)) (s' : Signal m) :
    minusCount (insertBool i true s') = minusCount s' := by
  rw [minusCount_def, minusCount_def]
  have hbij : (Finset.univ.filter fun r : Fin (m + 1) ↦ insertBool i true s' r = false) =
      (Finset.univ.filter fun j : Fin m ↦ s' j = false).map i.succAboveEmb := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.coe_succAboveEmb]
    constructor
    · intro hr
      have hne : r ≠ i := fun h ↦ by subst h; simp at hr
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨j, by simpa using hr, rfl⟩
    · rintro ⟨j, hj, rfl⟩; simpa using hj
  rw [hbij, Finset.card_map]

private lemma card_signal_minusCount {m : ℕ} (y : ℕ) :
    (Finset.univ.filter fun s' : Signal m ↦ minusCount s' = y).card = m.choose y := by
  let S' : Finset (Signal m) := Finset.univ.filter fun s' ↦ minusCount s' = y
  let P : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard y
  have heqv : S' ≃ P :=
    { toFun := fun s' ↦ ⟨Finset.univ.filter fun j ↦ s'.1 j = false,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [← minusCount_def]; exact (Finset.mem_filter.mp s'.2).2⟩⟩
      invFun := fun A ↦ ⟨fun j ↦ decide (j ∉ A.1), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          rw [minusCount_def]
          have hf : (Finset.univ.filter fun j ↦ decide (j ∉ A.1) = false) = A.1 := by
            ext j; simp
          rw [hf]; exact (Finset.mem_powersetCard.mp A.2).2⟩⟩
      left_inv := fun s' ↦ by ext j; cases hs : s'.1 j <;> simp [hs]
      right_inv := fun A ↦ by ext j; simp }
  rw [← Fintype.card_coe, Fintype.card_congr heqv, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_signal_coord_minusCount {m : ℕ} (i : Fin (m + 1)) (b₀ : Bool) (x : ℕ)
    (hb : b₀ = false → 1 ≤ x) :
    (Finset.univ.filter fun s : Signal (m + 1) ↦ s i = b₀ ∧ minusCount s = x).card =
      m.choose (if b₀ = false then x - 1 else x) := by
  let Sx : Finset (Signal (m + 1)) := Finset.univ.filter fun s ↦ s i = b₀ ∧ minusCount s = x
  let y := if b₀ = false then x - 1 else x
  let Sx' : Finset (Signal m) := Finset.univ.filter fun s' ↦ minusCount s' = y
  have hmc_step : ∀ s' : Signal m,
      minusCount (insertBool i b₀ s') =
        if b₀ = false then minusCount s' + 1 else minusCount s' := by
    intro s'
    cases b₀
    · simp [minusCount_insertBool_false]
    · simp [minusCount_insertBool_true]
  have hbij : Sx ≃ Sx' :=
    { toFun := fun s ↦ ⟨dropSignalEquiv i b₀ ⟨s.1, (Finset.mem_filter.mp s.2).2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hs1 := ((dropSignalEquiv i b₀).symm_apply_apply
            ⟨s.1, (Finset.mem_filter.mp s.2).2.1⟩).symm
          have hmc_s : minusCount s.1 = minusCount (insertBool i b₀ _) :=
            congrArg minusCount (congrArg Subtype.val hs1)
          rw [hmc_step] at hmc_s
          have hmx := (Finset.mem_filter.mp s.2).2.2
          cases b₀ with
          | false =>
            simp only [↓reduceIte] at hmc_s
            simp only [y, ↓reduceIte]
            omega
          | true =>
            simp only [Bool.true_eq_false, ↓reduceIte] at hmc_s
            simp only [y, Bool.true_eq_false, ↓reduceIte]
            omega⟩⟩
      invFun := fun s' ↦ ⟨insertBool i b₀ s'.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by
          rw [hmc_step]
          have hmx := (Finset.mem_filter.mp s'.2).2
          cases b₀ with
          | false =>
            have hx1 := hb rfl
            simp only [y, ↓reduceIte] at hmx ⊢; omega
          | true => simpa [y] using hmx⟩⟩
      left_inv := fun s ↦ by
        ext r
        exact congrFun (congrArg Subtype.val
          ((dropSignalEquiv i b₀).symm_apply_apply ⟨s.1, (Finset.mem_filter.mp s.2).2.1⟩)) r
      right_inv := fun s' ↦ by
        ext j; exact congrFun ((dropSignalEquiv i b₀).apply_symm_apply s'.1) j }
  rw [← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_coe]
  exact card_signal_minusCount y

private lemma signalProbReal_insertBool {m k : ℕ} (a b : ℝ) (i : Fin (m + 1))
    (γ' : LockConfig m k) (b₀ : Bool) (s' : Signal m) :
    signalProbReal (fun _ ↦ a) (fun _ ↦ b)
        ((dropUnlockedEquiv i).symm γ').1 (insertBool i b₀ s') =
      siteSignalWeight a b false b₀ * signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ' s' := by
  rw [signalProbReal_def, signalProbReal_def]
  change (∏ r : Fin (m + 1),
      siteSignalWeight a b (insertBool i false γ'.1 r) (insertBool i b₀ s' r)) =
    siteSignalWeight a b false b₀ *
      ∏ j : Fin m, siteSignalWeight a b (γ'.1 j) (s' j)
  rw [i.prod_univ_succAbove]
  simp

private lemma uniformPrior_split_succ {m k : ℕ} (hkm : k ≤ m) :
    ((m + 1).choose k : ℝ)⁻¹ * (m.choose k : ℝ) = (((m + 1) - k : ℕ) : ℝ) / (m + 1 : ℕ) := by
  have hc := Nat.choose_mul_succ_eq m k
  have hcm_pos : (0 : ℝ) < m.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkm)
  have hcm1_pos : (0 : ℝ) < (m + 1).choose k :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le hkm))
  have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hcR : (m.choose k : ℝ) * (m + 1 : ℕ) = ((m + 1).choose k : ℝ) * ((m + 1 - k : ℕ) : ℝ) := by
    exact_mod_cast hc
  field_simp; linarith

private lemma cond_inter_eq_div {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : MeasureTheory.Measure α) (E A : Set α) : (μ[|E]).real A = μ.real (E ∩ A) / μ.real E := by
  have heq : (μ[|E]).real A = (μ[|E]).real (E ∩ A) := by
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      ← Set.inter_assoc, Set.inter_self]
  rw [heq, ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete Set.inter_subset_left]

private lemma measureReal_signalSlice_sum {n k : ℕ}
    (μ : MeasureTheory.Measure (LockConfig n k × Signal n)) [MeasureTheory.IsFiniteMeasure μ]
    (P : LockConfig n k × Signal n → Prop) (i : Fin n) (b₀ : Bool) (x : ℕ)
    (hP : ∀ γ s, P (γ, s) → s i = b₀ ∧ minusCount s = x)
    (c : ℝ)
    (hc : ∀ s, s i = b₀ → minusCount s = x → μ.real {ω | P ω ∧ ω.2 = s} = c) :
    μ.real {ω | P ω} =
      ((Finset.univ.filter fun s : Signal n ↦ s i = b₀ ∧ minusCount s = x).card : ℝ) * c := by
  let Sx : Finset (Signal n) := Finset.univ.filter fun s ↦ s i = b₀ ∧ minusCount s = x
  have hunion : ({ω : LockConfig n k × Signal n | P ω}) =
      ⋃ s ∈ Sx, {ω : LockConfig n k × Signal n | P ω ∧ ω.2 = s} := by
    ext ⟨γ, s⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop, Sx]
    exact ⟨fun h ↦ ⟨s, hP γ s h, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  have hdisj : (Sx : Set (Signal n)).PairwiseDisjoint
      (fun s ↦ {ω : LockConfig n k × Signal n | P ω ∧ ω.2 = s}) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hmeas : ∀ s ∈ Sx,
      MeasurableSet {ω : LockConfig n k × Signal n | P ω ∧ ω.2 = s} :=
    fun _ _ ↦ MeasurableSet.of_discrete
  rw [hunion, MeasureTheory.measureReal_biUnion_finset hdisj hmeas]
  have hterm : ∀ s ∈ Sx, μ.real {ω | P ω ∧ ω.2 = s} = c := by
    intro s hs
    simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact hc s hs.1 hs.2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

end ReductionHelpers

section CoordinateMarginalsAndLemma1D

/-- Joint probability $P(T_i = 0, S = s)$ reduced to $(n - 1)$ boxes under uniform prior $\pi_*$. -/
theorem symJoint_lockFalse_signal {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) (s : Signal n) :
    (symJointPMF hk a b ha hb).toMeasure.real {ω | lockInd i ω = false ∧ ω.2 = s} =
      if s i = false then
        ((n - k : ℕ) : ℝ) / n * b * poissonBinomProb (n - 1) k a b (minusCount s - 1) /
          ((n - 1).choose (minusCount s - 1) : ℝ)
      else
        ((n - k : ℕ) : ℝ) / n * (1 - b) * poissonBinomProb (n - 1) k a b (minusCount s) /
          ((n - 1).choose (minusCount s) : ℝ) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hpred : (m + 1) - 1 = m := rfl
    rw [hpred]
    by_cases hkm : k ≤ m
    · let F : Finset (LockConfig (m + 1) k × Signal (m + 1)) :=
        Finset.univ.filter fun ω ↦ lockInd i ω = false ∧ ω.2 = s
      have hset : ({ω : LockConfig (m + 1) k × Signal (m + 1) |
          lockInd i ω = false ∧ ω.2 = s}) = (F : Set _) := by ext ω; simp [F]
      rw [MeasureTheory.Measure.real_def, hset, symJointPMF_def, PMF.toMeasure_apply_finset,
        ENNReal.toReal_sum (fun ω _ ↦ (jointPMF _ _ _ _ _).apply_ne_top ω)]
      have hF_bij : ∑ ω ∈ F, (jointPMF (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b)
            (fun _ ↦ ha) (fun _ ↦ hb) ω).toReal =
          ∑ γ' : LockConfig m k,
            ((m + 1).choose k : ℝ)⁻¹ *
              signalProbReal (fun _ ↦ a) (fun _ ↦ b) ((dropUnlockedEquiv i).symm γ').1 s := by
        have h1 : ∑ ω ∈ F, (jointPMF (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b)
              (fun _ ↦ ha) (fun _ ↦ hb) ω).toReal =
            ∑ γ : {γ : LockConfig (m + 1) k // γ.1 i = false},
              ((m + 1).choose k : ℝ)⁻¹ * signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ.1 s := by
          refine Finset.sum_bij (fun ω hω ↦ ⟨ω.1, by
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hω
              rw [← lockInd_apply i ω.1 ω.2]; exact hω.1⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro ω₁ hω₁ ω₂ hω₂ heq
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hω₁ hω₂
            exact Prod.ext (Subtype.ext_iff.mp heq) (hω₁.2.trans hω₂.2.symm)
          · intro γ _
            refine ⟨(γ.1, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            simp [lockInd_apply, γ.2]
          · intro ⟨γ, s'⟩ hω
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hω
            rcases hω with ⟨_, rfl⟩
            rw [jointPMF_apply, ENNReal.toReal_mul, uniformPrior_toReal,
              ENNReal.toReal_ofReal (signalProbReal_nonneg (fun _ ↦ ha) (fun _ ↦ hb) γ s')]
        rw [h1]
        exact Fintype.sum_equiv (dropUnlockedEquiv i) _ _ fun γ ↦ by
          rw [(dropUnlockedEquiv i).symm_apply_apply γ]
      rw [hF_bij]
      let s' : Signal m := dropSignalEquiv i (s i) ⟨s, rfl⟩
      have hs_eq : s = insertBool i (s i) s' :=
        congrArg Subtype.val ((dropSignalEquiv i (s i)).symm_apply_apply ⟨s, rfl⟩).symm
      have hprob_sum : ∑ γ' : LockConfig m k,
          ((m + 1).choose k : ℝ)⁻¹ *
            signalProbReal (fun _ ↦ a) (fun _ ↦ b) ((dropUnlockedEquiv i).symm γ').1 s =
          ((m + 1).choose k : ℝ)⁻¹ * (m.choose k : ℝ) * siteSignalWeight a b false (s i) *
            priorSignalProb (uniformPrior hkm) (fun _ ↦ a) (fun _ ↦ b) s' := by
        have hterm : ∀ γ' : LockConfig m k,
            ((m + 1).choose k : ℝ)⁻¹ *
              signalProbReal (fun _ ↦ a) (fun _ ↦ b) ((dropUnlockedEquiv i).symm γ').1 s =
            (((m + 1).choose k : ℝ)⁻¹ * (m.choose k : ℝ) * siteSignalWeight a b false (s i)) *
              ((uniformPrior hkm γ').toReal * signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ' s') := by
          intro γ'
          conv_lhs => rw [hs_eq]
          rw [signalProbReal_insertBool, uniformPrior_toReal]
          have hcm_ne : (m.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
          field_simp
        simp_rw [hterm, ← Finset.mul_sum, ← priorSignalProb_def]
      rw [hprob_sum, uniformPrior_split_succ hkm]
      have hs'_prob := prop4_signal_inter_minusCount hkm a b ha hb s'
      have hs'_eq := (prop1_priorSignalProb (uniformPrior hkm) (fun _ ↦ a) (fun _ ↦ b)
        (fun _ ↦ ha) (fun _ ↦ hb) s').trans (priorSignalProb_def _ _ _ s').symm
      rw [symJointPMF_def, hs'_eq] at hs'_prob
      rw [hs'_prob]
      have hmc : minusCount s =
          if s i = false then minusCount s' + 1 else minusCount s' := by
        conv_lhs => rw [hs_eq]
        cases hsi : s i
        · simp [minusCount_insertBool_false]
        · simp [minusCount_insertBool_true]
      cases hsi : s i
      · simp only [hsi, ↓reduceIte] at hmc ⊢
        simp only [siteSignalWeight_false_false, hmc, Nat.add_sub_cancel]; ring
      · simp only [hsi, Bool.true_eq_false, ↓reduceIte] at hmc ⊢
        simp only [siteSignalWeight_false_true, hmc]; ring
    · have hk_eq : k = m + 1 := by omega
      subst hk_eq
      have hset : ({ω : LockConfig (m + 1) (m + 1) × Signal (m + 1) |
          lockInd i ω = false ∧ ω.2 = s}) = (∅ : Set _) := by
        ext ⟨γ, s'⟩
        simp only [Set.mem_ofPred_eq, lockInd_apply, Set.mem_empty_iff_false, iff_false, not_and]
        intro hgi _
        have hc := card_unlocked_eq γ
        rw [Nat.sub_self, Finset.card_eq_zero] at hc
        have hi_mem : i ∈ Finset.univ.filter (fun j ↦ γ.1 j = false) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩
        rw [hc] at hi_mem; exact Finset.notMem_empty i hi_mem
      rw [hset, MeasureTheory.measureReal_empty, Nat.sub_self, Nat.cast_zero, zero_div]
      split_ifs <;> simp

/-- Formula `(\ref{PC2})`: $P(T_i = 0, S_i = 0, N = x) = \frac{n - k}{n} b \, g_{n - 1, k}(x - 1)$
for $x \ge 1$ (and $0$ for $x = 0$). -/
theorem symJoint_lockFalse_signalFalse_minusCount {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) (x : ℕ) :
    (symJointPMF hk a b ha hb).toMeasure.real
        {ω | lockInd i ω = false ∧ signalInd i ω = false ∧ minusCount ω.2 = x} =
      if 1 ≤ x then ((n - k : ℕ) : ℝ) / n * b * poissonBinomProb (n - 1) k a b (x - 1) else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hpred : (m + 1) - 1 = m := rfl
    rw [hpred]
    by_cases hx0 : x = 0
    · subst hx0
      have hset : ({ω : LockConfig (m + 1) k × Signal (m + 1) |
          lockInd i ω = false ∧ signalInd i ω = false ∧ minusCount ω.2 = 0}) = ∅ := by
        ext ⟨γ, s⟩
        simp only [Set.mem_ofPred_eq, signalInd_apply, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro _ hsi hcnt
        rw [minusCount_def, Finset.card_eq_zero] at hcnt
        have hmem : i ∈ Finset.univ.filter (fun j ↦ s j = false) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsi⟩
        rw [hcnt] at hmem; exact Finset.notMem_empty i hmem
      rw [hset, MeasureTheory.measureReal_empty]; simp
    · have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx0
      simp only [hx1, ↓reduceIte]
      by_cases hxn : x ≤ m + 1
      · let μ := (symJointPMF hk a b ha hb).toMeasure
        have hsum := measureReal_signalSlice_sum μ
          (fun ω ↦ lockInd i ω = false ∧ signalInd i ω = false ∧ minusCount ω.2 = x)
          i false x (fun γ s h ↦ ⟨by simpa [signalInd_apply] using h.2.1, h.2.2⟩)
          (((m + 1 - k : ℕ) : ℝ) / (m + 1 : ℕ) * b * poissonBinomProb m k a b (x - 1) /
            (m.choose (x - 1) : ℝ))
          (fun s hsi hmc ↦ by
            have hev : {ω : LockConfig (m + 1) k × Signal (m + 1) |
                (lockInd i ω = false ∧ signalInd i ω = false ∧ minusCount ω.2 = x) ∧
                  ω.2 = s} =
                {ω | lockInd i ω = false ∧ ω.2 = s} := by
              ext ⟨γ, s'⟩; simp only [Set.mem_ofPred_eq, signalInd_apply]
              exact ⟨fun ⟨h, hs'⟩ ↦ ⟨h.1, hs'⟩, fun ⟨h1, hs'⟩ ↦ ⟨⟨h1, hs' ▸ hsi, hs' ▸ hmc⟩, hs'⟩⟩
            have h := symJoint_lockFalse_signal hk a b ha hb i s
            rw [hpred] at h
            rw [hev, h]
            simp [hsi, hmc])
        rw [hsum, card_signal_coord_minusCount i false x (fun _ ↦ hx1)]
        simp only [↓reduceIte]
        have hch_ne : (m.choose (x - 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        rw [mul_div_cancel₀ _ hch_ne]
      · have hgt : m + 1 < x := Nat.lt_of_not_ge hxn
        have hset : ({ω : LockConfig (m + 1) k × Signal (m + 1) |
            lockInd i ω = false ∧ signalInd i ω = false ∧ minusCount ω.2 = x}) = ∅ := by
          ext ⟨γ, s⟩
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ _ hcnt; have hle := minusCount_le s; omega
        rw [hset, MeasureTheory.measureReal_empty]
        by_cases hkm : k ≤ m
        · rw [poissonBinomProb_eq_zero_of_lt hkm (by omega : m < x - 1), mul_zero]
        · have hk_eq : k = m + 1 := by omega
          subst hk_eq; simp

/-- Formula `(\ref{PC2})`: $P(T_i = 0, S_i = 1, N = x) =
\frac{n - k}{n} (1 - b) \, g_{n - 1, k}(x)$ for $x < n$ (and $0$ for $x \ge n$). -/
theorem symJoint_lockFalse_signalTrue_minusCount {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) (x : ℕ) :
    (symJointPMF hk a b ha hb).toMeasure.real
        {ω | lockInd i ω = false ∧ signalInd i ω = true ∧ minusCount ω.2 = x} =
      if x < n then ((n - k : ℕ) : ℝ) / n * (1 - b) * poissonBinomProb (n - 1) k a b x else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hpred : (m + 1) - 1 = m := rfl
    rw [hpred]
    by_cases hxm : x < m + 1
    · simp only [hxm, ↓reduceIte]
      have hxle : x ≤ m := Nat.lt_succ_iff.mp hxm
      let μ := (symJointPMF hk a b ha hb).toMeasure
      have hsum := measureReal_signalSlice_sum μ
        (fun ω ↦ lockInd i ω = false ∧ signalInd i ω = true ∧ minusCount ω.2 = x)
        i true x (fun γ s h ↦ ⟨by simpa [signalInd_apply] using h.2.1, h.2.2⟩)
        (((m + 1 - k : ℕ) : ℝ) / (m + 1 : ℕ) * (1 - b) * poissonBinomProb m k a b x /
          (m.choose x : ℝ))
        (fun s hsi hmc ↦ by
          have hev : {ω : LockConfig (m + 1) k × Signal (m + 1) |
              (lockInd i ω = false ∧ signalInd i ω = true ∧ minusCount ω.2 = x) ∧
                ω.2 = s} =
              {ω | lockInd i ω = false ∧ ω.2 = s} := by
            ext ⟨γ, s'⟩; simp only [Set.mem_ofPred_eq, signalInd_apply]
            exact ⟨fun ⟨h, hs'⟩ ↦ ⟨h.1, hs'⟩, fun ⟨h1, hs'⟩ ↦ ⟨⟨h1, hs' ▸ hsi, hs' ▸ hmc⟩, hs'⟩⟩
          have h := symJoint_lockFalse_signal hk a b ha hb i s
          rw [hpred] at h
          rw [hev, h]
          simp [hsi, hmc])
      rw [hsum, card_signal_coord_minusCount i true x (fun h ↦ by simp at h)]
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hch_ne : (m.choose x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hxle).ne'
      rw [mul_div_cancel₀ _ hch_ne]
    · simp only [hxm, ↓reduceIte]
      have hset : ({ω : LockConfig (m + 1) k × Signal (m + 1) |
          lockInd i ω = false ∧ signalInd i ω = true ∧ minusCount ω.2 = x}) = ∅ := by
        ext ⟨γ, s⟩
        simp only [Set.mem_ofPred_eq, signalInd_apply, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro _ hsi hcnt
        have hlt : minusCount s < m + 1 := by
          rw [minusCount_def]
          have hsub : (Finset.univ.filter fun j : Fin (m + 1) ↦ s j = false) ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
            exact ⟨i, Finset.mem_univ i, by simp [hsi]⟩
          simpa using Finset.card_lt_card hsub
        omega
      rw [hset, MeasureTheory.measureReal_empty]

/-- Formula `(\ref{PC2})`: $P(S_i = 0, N = x) = g_{n,k}(x) \frac{x}{n}$. -/
theorem symJoint_signalCoord_minusCount_false {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) (x : ℕ) :
    (symJointPMF hk a b ha hb).toMeasure.real
        {ω | signalInd i ω = false ∧ minusCount ω.2 = x} =
      poissonBinomProb n k a b x * (x : ℝ) / n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases hx0 : x = 0
    · subst hx0
      have hset : ({ω : LockConfig (m + 1) k × Signal (m + 1) |
          signalInd i ω = false ∧ minusCount ω.2 = 0}) = ∅ := by
        ext ⟨γ, s⟩
        simp only [Set.mem_ofPred_eq, signalInd_apply, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hsi hcnt
        rw [minusCount_def, Finset.card_eq_zero] at hcnt
        have hmem : i ∈ Finset.univ.filter (fun j ↦ s j = false) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsi⟩
        rw [hcnt] at hmem; exact Finset.notMem_empty i hmem
      rw [hset, MeasureTheory.measureReal_empty, Nat.cast_zero, mul_zero, zero_div]
    · by_cases hxn : x ≤ m + 1
      · have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx0
        let μ := (symJointPMF hk a b ha hb).toMeasure
        have hsum := measureReal_signalSlice_sum μ
          (fun ω ↦ signalInd i ω = false ∧ minusCount ω.2 = x)
          i false x (fun γ s h ↦ ⟨by simpa [signalInd_apply] using h.1, h.2⟩)
          (poissonBinomProb (m + 1) k a b x / ((m + 1).choose x : ℝ))
          (fun s hsi hmc ↦ by
            have hev : {ω : LockConfig (m + 1) k × Signal (m + 1) |
                (signalInd i ω = false ∧ minusCount ω.2 = x) ∧ ω.2 = s} = {ω | ω.2 = s} := by
              ext ⟨γ, s'⟩; simp only [Set.mem_ofPred_eq, signalInd_apply]
              exact ⟨fun ⟨_, hs'⟩ ↦ hs', fun hs' ↦ ⟨⟨hs' ▸ hsi, hs' ▸ hmc⟩, hs'⟩⟩
            rw [hev, prop4_signal_inter_minusCount, hmc])
        rw [hsum, card_signal_coord_minusCount i false x (fun _ ↦ hx1)]
        simp only [↓reduceIte]
        have hch_id : (m + 1) * m.choose (x - 1) = (m + 1).choose x * x := by
          have h := Nat.add_one_mul_choose_eq m (x - 1)
          rwa [show x - 1 + 1 = x by omega] at h
        have hchR : ((m + 1 : ℕ) : ℝ) * (m.choose (x - 1) : ℝ) =
            ((m + 1).choose x : ℝ) * (x : ℝ) := by exact_mod_cast hch_id
        have hch_ne : ((m + 1).choose x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hxn).ne'
        have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_pos m).ne'
        field_simp
        calc (m.choose (x - 1) : ℝ) * poissonBinomProb (m + 1) k a b x * ((m + 1 : ℕ) : ℝ)
            = (((m + 1 : ℕ) : ℝ) * (m.choose (x - 1) : ℝ)) * poissonBinomProb (m + 1) k a b x := by
                ring
          _ = (((m + 1).choose x : ℝ) * (x : ℝ)) * poissonBinomProb (m + 1) k a b x := by
                rw [hchR]
          _ = poissonBinomProb (m + 1) k a b x * ((m + 1).choose x : ℝ) * (x : ℝ) := by ring
      · have hgt : m + 1 < x := Nat.lt_of_not_ge hxn
        have hset : ({ω : LockConfig (m + 1) k × Signal (m + 1) |
            signalInd i ω = false ∧ minusCount ω.2 = x}) = ∅ := by
          ext ⟨γ, s⟩
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ hcnt; have hle := minusCount_le s; omega
        rw [hset, MeasureTheory.measureReal_empty,
          poissonBinomProb_eq_zero_of_lt hk hgt, zero_mul, zero_div]

/-- Formula `(\ref{PC2})`: $P(S_i = 1, N = x) = g_{n,k}(x) \frac{n - x}{n}$
for $x \le n$ (and $0$ for $x > n$). -/
theorem symJoint_signalCoord_minusCount_true {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) (x : ℕ) :
    (symJointPMF hk a b ha hb).toMeasure.real
        {ω | signalInd i ω = true ∧ minusCount ω.2 = x} =
      poissonBinomProb n k a b x * ((n - x : ℕ) : ℝ) / n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases hxm : x < m + 1
    · have hxle : x ≤ m := Nat.lt_succ_iff.mp hxm
      let μ := (symJointPMF hk a b ha hb).toMeasure
      have hsum := measureReal_signalSlice_sum μ
        (fun ω ↦ signalInd i ω = true ∧ minusCount ω.2 = x)
        i true x (fun γ s h ↦ ⟨by simpa [signalInd_apply] using h.1, h.2⟩)
        (poissonBinomProb (m + 1) k a b x / ((m + 1).choose x : ℝ))
        (fun s hsi hmc ↦ by
          have hev : {ω : LockConfig (m + 1) k × Signal (m + 1) |
              (signalInd i ω = true ∧ minusCount ω.2 = x) ∧ ω.2 = s} = {ω | ω.2 = s} := by
            ext ⟨γ, s'⟩; simp only [Set.mem_ofPred_eq, signalInd_apply]
            exact ⟨fun ⟨_, hs'⟩ ↦ hs', fun hs' ↦ ⟨⟨hs' ▸ hsi, hs' ▸ hmc⟩, hs'⟩⟩
          rw [hev, prop4_signal_inter_minusCount, hmc])
      rw [hsum, card_signal_coord_minusCount i true x (fun h ↦ by simp at h)]
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hch_id : m.choose x * (m + 1) = (m + 1).choose x * (m + 1 - x) :=
        Nat.choose_mul_succ_eq m x
      have hchR : (m.choose x : ℝ) * ((m + 1 : ℕ) : ℝ) =
          ((m + 1).choose x : ℝ) * ((m + 1 - x : ℕ) : ℝ) := by exact_mod_cast hch_id
      have hch_ne : ((m + 1).choose x : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt hxm)).ne'
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_pos m).ne'
      field_simp
      calc (m.choose x : ℝ) * poissonBinomProb (m + 1) k a b x * ((m + 1 : ℕ) : ℝ)
          = ((m.choose x : ℝ) * ((m + 1 : ℕ) : ℝ)) * poissonBinomProb (m + 1) k a b x := by ring
        _ = (((m + 1).choose x : ℝ) * ((m + 1 - x : ℕ) : ℝ)) *
              poissonBinomProb (m + 1) k a b x := by rw [hchR]
        _ = poissonBinomProb (m + 1) k a b x * ((m + 1).choose x : ℝ) *
              ((m + 1 - x : ℕ) : ℝ) := by ring
    · have hle : m + 1 ≤ x := Nat.le_of_not_lt hxm
      have hset : ({ω : LockConfig (m + 1) k × Signal (m + 1) |
          signalInd i ω = true ∧ minusCount ω.2 = x}) = ∅ := by
        ext ⟨γ, s⟩
        simp only [Set.mem_ofPred_eq, signalInd_apply, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hsi hcnt
        have hlt : minusCount s < m + 1 := by
          rw [minusCount_def]
          have hsub : (Finset.univ.filter fun j : Fin (m + 1) ↦ s j = false) ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
            exact ⟨i, Finset.mem_univ i, by simp [hsi]⟩
          simpa using Finset.card_lt_card hsub
        omega
      rw [hset, MeasureTheory.measureReal_empty, Nat.sub_eq_zero_of_le hle, Nat.cast_zero,
        mul_zero, zero_div]

/-- **Lemma 1(d)** (`\label{Lem1}`, `\ref{alx}`), explicit formula when $s_i = 0$ (minus):
$\alpha_i(s, \pi_*) = \frac{n - k}{x} b \, \frac{g_{n - 1, k}(x - 1)}{g_{n, k}(x)}$
where $x = N(s)$. -/
theorem lem1_posteriorUnlocked_false {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) (s : Signal n)
    (hs : s i = false) :
    posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) i s =
      ((n - k : ℕ) : ℝ) / (minusCount s : ℝ) * b *
        poissonBinomProb (n - 1) k a b (minusCount s - 1) /
        poissonBinomProb n k a b (minusCount s) := by
  have hx1 : 1 ≤ minusCount s := by
    rw [minusCount_def]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs⟩⟩
  have hxn : minusCount s ≤ n := minusCount_le s
  have hp := prop1_posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b)
    (fun _ ↦ ha) (fun _ ↦ hb) i s
  rw [← symJointPMF_def, cond_inter_eq_div] at hp
  have hinter : ({ω : LockConfig n k × Signal n | ω.2 = s} ∩ {ω | lockInd i ω = false}) =
      {ω | lockInd i ω = false ∧ ω.2 = s} := by ext ω; simp [and_comm]
  rw [hinter, symJoint_lockFalse_signal, prop4_signal_inter_minusCount] at hp
  simp only [hs, ↓reduceIte] at hp
  have hch_id : n * (n - 1).choose (minusCount s - 1) = n.choose (minusCount s) * minusCount s := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      have h := Nat.add_one_mul_choose_eq m (minusCount s - 1)
      rwa [show minusCount s - 1 + 1 = minusCount s by omega] at h
  have hchR : (n : ℝ) * ((n - 1).choose (minusCount s - 1) : ℝ) =
      (n.choose (minusCount s) : ℝ) * (minusCount s : ℝ) := by exact_mod_cast hch_id
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have hx_ne : (minusCount s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcm1_ne : ((n - 1).choose (minusCount s - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : minusCount s - 1 ≤ n - 1)).ne'
  have hcn_ne : (n.choose (minusCount s) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hxn).ne'
  rw [← hp]
  by_cases hg : poissonBinomProb n k a b (minusCount s) = 0
  · simp [hg]
  · field_simp
    calc ((n - k : ℕ) : ℝ) * b * poissonBinomProb (n - 1) k a b (minusCount s - 1) *
          (n.choose (minusCount s) : ℝ) * (minusCount s : ℝ)
        = ((n - k : ℕ) : ℝ) * b * poissonBinomProb (n - 1) k a b (minusCount s - 1) *
            ((n.choose (minusCount s) : ℝ) * (minusCount s : ℝ)) := by ring
      _ = ((n - k : ℕ) : ℝ) * b * poissonBinomProb (n - 1) k a b (minusCount s - 1) *
            ((n : ℝ) * ((n - 1).choose (minusCount s - 1) : ℝ)) := by rw [← hchR]
      _ = ((n - k : ℕ) : ℝ) * (n : ℝ) * b * poissonBinomProb (n - 1) k a b (minusCount s - 1) *
            ((n - 1).choose (minusCount s - 1) : ℝ) := by ring

/-- **Lemma 1(d)** (`\label{Lem1}`, `\ref{alx}`), explicit formula when $s_i = 1$ (plus):
$\alpha_i(s, \pi_*) = \frac{n - k}{n - x} (1 - b) \, \frac{g_{n - 1, k}(x)}{g_{n, k}(x)}$
where $x = N(s)$. -/
theorem lem1_posteriorUnlocked_true {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) (s : Signal n)
    (hs : s i = true) :
    posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) i s =
      ((n - k : ℕ) : ℝ) / ((n - minusCount s : ℕ) : ℝ) * (1 - b) *
        poissonBinomProb (n - 1) k a b (minusCount s) /
        poissonBinomProb n k a b (minusCount s) := by
  have hxlt : minusCount s < n := by
    rw [minusCount_def]
    have hsub : (Finset.univ.filter fun j : Fin n ↦ s j = false) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      exact ⟨i, Finset.mem_univ i, by simp [hs]⟩
    simpa using Finset.card_lt_card hsub
  have hp := prop1_posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b)
    (fun _ ↦ ha) (fun _ ↦ hb) i s
  rw [← symJointPMF_def, cond_inter_eq_div] at hp
  have hinter : ({ω : LockConfig n k × Signal n | ω.2 = s} ∩ {ω | lockInd i ω = false}) =
      {ω | lockInd i ω = false ∧ ω.2 = s} := by ext ω; simp [and_comm]
  rw [hinter, symJoint_lockFalse_signal, prop4_signal_inter_minusCount] at hp
  simp only [hs, Bool.true_eq_false, ↓reduceIte] at hp
  have hch_id : (n - 1).choose (minusCount s) * n =
      n.choose (minusCount s) * (n - minusCount s) := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ m => exact Nat.choose_mul_succ_eq m (minusCount s)
  have hchR : ((n - 1).choose (minusCount s) : ℝ) * (n : ℝ) =
      (n.choose (minusCount s) : ℝ) * ((n - minusCount s : ℕ) : ℝ) := by exact_mod_cast hch_id
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have hnx_ne : ((n - minusCount s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcm1_ne : ((n - 1).choose (minusCount s) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : minusCount s ≤ n - 1)).ne'
  have hcn_ne : (n.choose (minusCount s) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : minusCount s ≤ n)).ne'
  rw [← hp]
  by_cases hg : poissonBinomProb n k a b (minusCount s) = 0
  · simp [hg]
  · field_simp
    calc ((n - k : ℕ) : ℝ) * (1 - b) * poissonBinomProb (n - 1) k a b (minusCount s) *
          (n.choose (minusCount s) : ℝ) * ((n - minusCount s : ℕ) : ℝ)
        = ((n - k : ℕ) : ℝ) * (1 - b) * poissonBinomProb (n - 1) k a b (minusCount s) *
            ((n.choose (minusCount s) : ℝ) * ((n - minusCount s : ℕ) : ℝ)) := by ring
      _ = ((n - k : ℕ) : ℝ) * (1 - b) * poissonBinomProb (n - 1) k a b (minusCount s) *
            (((n - 1).choose (minusCount s) : ℝ) * (n : ℝ)) := by rw [← hchR]
      _ = ((n - k : ℕ) : ℝ) * (n : ℝ) * (1 - b) * poissonBinomProb (n - 1) k a b (minusCount s) *
            ((n - 1).choose (minusCount s) : ℝ) := by ring

/-- **Lemma 1(d)** (`\label{Lem1}`, `\ref{alx}`): under uniform prior $\pi_*$,
$P(T_i = 0 \mid S = s, N = x) = P(T_i = 0 \mid S_i = s_i, N = x)$ for $x = N(s)$. -/
theorem lem1_posteriorUnlocked_eq_coord {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) (s : Signal n) :
    ((symJointPMF hk a b ha hb).toMeasure)[|{ω | ω.2 = s ∧ minusCount ω.2 = minusCount s}].real
        {ω | lockInd i ω = false} =
      ((symJointPMF hk a b ha hb).toMeasure)[|
          {ω | signalInd i ω = s i ∧ minusCount ω.2 = minusCount s}].real
        {ω | lockInd i ω = false} := by
  have hev : {ω : LockConfig n k × Signal n | ω.2 = s ∧ minusCount ω.2 = minusCount s} =
      {ω | ω.2 = s} := by
    ext ω; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro h; rw [h]
  rw [hev, symJointPMF_def, prop1_posteriorUnlocked, ← symJointPMF_def, cond_inter_eq_div]
  have hinter : ({ω : LockConfig n k × Signal n |
        signalInd i ω = s i ∧ minusCount ω.2 = minusCount s} ∩ {ω | lockInd i ω = false}) =
      {ω | lockInd i ω = false ∧ signalInd i ω = s i ∧ minusCount ω.2 = minusCount s} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [hinter]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  cases hsi : s i
  · have hx1 : 1 ≤ minusCount s := by
      rw [minusCount_def]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsi⟩⟩
    have hx_ne : (minusCount s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [lem1_posteriorUnlocked_false hk a b ha hb i s hsi,
      symJoint_lockFalse_signalFalse_minusCount, symJoint_signalCoord_minusCount_false]
    simp only [hx1, ↓reduceIte]
    by_cases hg : poissonBinomProb n k a b (minusCount s) = 0
    · simp [hg]
    · field_simp
  · have hxlt : minusCount s < n := by
      rw [minusCount_def]
      have hsub : (Finset.univ.filter fun j : Fin n ↦ s j = false) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
        exact ⟨i, Finset.mem_univ i, by simp [hsi]⟩
      simpa using Finset.card_lt_card hsub
    have hnx_ne : ((n - minusCount s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [lem1_posteriorUnlocked_true hk a b ha hb i s hsi,
      symJoint_lockFalse_signalTrue_minusCount, symJoint_signalCoord_minusCount_true]
    simp only [hxlt, ↓reduceIte]
    by_cases hg : poissonBinomProb n k a b (minusCount s) = 0
    · simp [hg]
    · field_simp

/-- Boundary symmetry when $N(s) = 0$ or $N(s) = n$: every box has posterior unlocked
probability $\alpha_i(s, \pi_*) = (n - k) / n$ whenever $p(s \mid \pi_*) \ne 0$. -/
theorem posteriorUnlocked_uniform_eq_zero_or_n {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (s : Signal n) (hx : minusCount s = 0 ∨ minusCount s = n)
    (hs : priorSignalProb (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) s ≠ 0) (i : Fin n) :
    posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) i s = ((n - k : ℕ) : ℝ) / n := by
  have hconst : ∀ j : Fin n,
      posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) j s =
        posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) i s := by
    intro j
    let τ := Equiv.swap i j
    have hperm_s : permSignal τ s = s := by
      rcases hx with h0 | hn
      · ext r
        have hfalse : ∀ u : Fin n, s u = true := by
          intro u; by_contra hu
          have hmem : u ∈ Finset.univ.filter fun q ↦ s q = false :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, Bool.eq_false_iff.mpr hu⟩
          rw [minusCount_def, Finset.card_eq_zero] at h0
          rw [h0] at hmem; exact Finset.notMem_empty u hmem
        simp [permSignal_apply, hfalse]
      · ext r
        have hfalse : ∀ u : Fin n, s u = false := by
          intro u; by_contra hu
          have hsub : (Finset.univ.filter fun q : Fin n ↦ s q = false) ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
            exact ⟨u, Finset.mem_univ u, by simp [hu]⟩
          have hlt := Finset.card_lt_card hsub
          rw [Finset.card_univ, Fintype.card_fin, ← minusCount_def] at hlt; omega
        simp [permSignal_apply, hfalse]
    let eτ : LockConfig n k ≃ LockConfig n k :=
      { toFun := permLock τ
        invFun := permLock τ⁻¹
        left_inv := fun γ ↦ by rw [← permLock_mul, inv_mul_cancel, permLock_one]
        right_inv := fun γ ↦ by rw [← permLock_mul, mul_inv_cancel, permLock_one] }
    rw [posteriorUnlocked_def, posteriorUnlocked_def, Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv eτ _ _ fun γ ↦ ?_
    have hcond : γ.1 j = false ↔ (eτ γ).1 i = false := by
      change γ.1 j = false ↔ (permLock τ γ).1 i = false
      simp only [permLock_apply, τ, Equiv.symm_swap, Equiv.swap_apply_left]
    by_cases h1 : γ.1 j = false
    · have h2 : (eτ γ).1 i = false := hcond.mp h1
      simp only [h1, h2, ↓reduceIte, posteriorLock_def, uniformPrior_toReal]
      have hsig : signalProbReal (fun _ ↦ a) (fun _ ↦ b) (eτ γ) s =
          signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s := by
        change signalProbReal (fun _ ↦ a) (fun _ ↦ b) (permLock τ γ) s = _
        conv_lhs => rw [← hperm_s]
        exact signalProbReal_perm a b τ γ s
      rw [hsig]
    · have h2 : ¬((eτ γ).1 i = false) := fun h ↦ h1 (hcond.mpr h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
  have hsum := prop1_posteriorUnlocked_sum (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) hk s hs
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  rw [eq_div_iff hn_ne, mul_comm, Nat.cast_sub hk, hsum]

end CoordinateMarginalsAndLemma1D

end Papers.arxiv_2307_01810
