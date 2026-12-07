module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo R. Mendoza, Dylan Antonio SJ.
   Talabis, Editha C. Jose, Lauro L. Fontanil, "Absolute Concentration Robustness in Rank-One
   Kinetic Systems", arXiv:2304.03611v1, https://arxiv.org/abs/2304.03611v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ReactionNetwork.LogParam

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_03611.Multistationary

/-!
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eduardo R. Mendoza, Dylan Antonio SJ.
Talabis, Editha C. Jose, Lauro L. Fontanil, "Absolute Concentration Robustness in Rank-One
Kinetic Systems", arXiv:2304.03611v1, https://arxiv.org/abs/2304.03611v1. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

/-!
# Positive Equilibria Variation, Lower Bounds, and Independent Subnetworks

Formalization of Section 5 (Theorems/Propositions/Corollaries 5.1.1–5.3.3) of Eduardo R. Mendoza,
Dylan Antonio SJ. Talabis, Editha C. Jose, and Lauro L. Fontanil, *Absolute Concentration
Robustness in Rank-One Kinetic Systems* (`arXiv:2304.03611v1`):

1. **Positive equilibria variation (`equilibriaVariation`, Definition 5.1.1)**:
   `v_+(N, K) = (m - m_ACR) / m ∈ [0, 1]`.
2. **Characterization of extreme values (`Proposition 5.1.1`) and multistationarity corollaries
   (`Corollary 5.1.1`)**:
   - `v_+(N, K) = 0 ↔ (N.posEquilibria K).Subsingleton` (when `E_+(N, K) ≠ ∅`);
   - `v_+(N, K) = 1 ↔ ∀ X, ¬ N.HasACR K X`;
   - if `(N, K)` is multistationary, then `1 / m ≤ v_+(N, K)` (and `v_+ = 0 → monostationary`);
   - if `N` is open (`S = ℝ^S`) and `0 < v_+(N, K)` (with `E_+ ≠ ∅`), then `(N, K)` is
     multistationary.
3. **Rank-one multistationary lower bound (`Proposition 5.1.2`)**:
   `|supp v| / m ≤ v_+(N, K)` and `1 / m ≤ |supp v| / m` for any basis vector `v` of `S`.
4. **Transformed equilibria difference space (`Definitions 5.1.2–5.1.3`, `Proposition 5.1.3`)**:
   Hernandez–Mendoza's bound `m_ACR ≤ m - dim ⟨Δ_φ E_+⟩` and `dim ⟨Δ_φ E_+⟩ / m ≤ v_+(N, K)` for
   any map `φ : ℝ → ℝ` injective on `(0, ∞)`.
5. **PLP and weakly reversible deficiency-zero PL-RDK bounds (Section 5.2)**:
   `1 - dim P_E / m ≤ v_+(N, K)` for PLP systems and `1 - dim S̃ / m ≤ v_+(N, K)` for weakly
   reversible deficiency-zero PL-RDK systems with `E_+ ≠ ∅`.
6. **Embedded vs. non-embedded and independent subnetworks (`Propositions 5.3.1–5.3.3`)**:
   `m - m'_{ACR} = (m' - m'_{ACR}) + (m - m')`,
   `0 ≤ ṽ_+(N', K') - v_+(N', K') ≤ (m - m') / m`, and `v_+(N, K) ≤ ṽ_+(N', K')` for every
   component of an independent reaction decomposition.
-/

public section

open Finset Function Dynamics

namespace Papers.arxiv_2304_03611

/-! ### 1. Positive Equilibria Variation and Extreme Values (Section 5.1) -/

section EquilibriaVariationCore

/-- **Definition 5.1.1**: The positive equilibria variation of `(N, K)` is
`v_+(N, K) = (m - m_ACR) / m`. -/
@[expose] noncomputable def equilibriaVariation {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (K : (S → ℝ) → ↥N.reactions → ℝ) : ℝ :=
  ((N.numSpecies : ℝ) - (N.numACRSpecies K : ℝ)) / (N.numSpecies : ℝ)

theorem equilibriaVariation_def {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (K : (S → ℝ) → ↥N.reactions → ℝ) :
    equilibriaVariation N K =
      ((N.numSpecies : ℝ) - (N.numACRSpecies K : ℝ)) / (N.numSpecies : ℝ) := rfl

/-- Basic range bounds `0 ≤ v_+(N, K) ≤ 1`. -/
theorem equilibriaVariation_nonneg {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (K : (S → ℝ) → ↥N.reactions → ℝ) :
    0 ≤ equilibriaVariation N K := by
  have hm_pos : (0 : ℝ) < N.numSpecies := by exact_mod_cast N.numSpecies_pos
  have hle : (N.numACRSpecies K : ℝ) ≤ N.numSpecies := by
    exact_mod_cast N.numACRSpecies_le_numSpecies K
  rw [equilibriaVariation_def]
  exact div_nonneg (by linarith) hm_pos.le

/-- Upper bound `v_+(N, K) ≤ 1` for the equilibria variation. -/
theorem equilibriaVariation_le_one {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (K : (S → ℝ) → ↥N.reactions → ℝ) :
    equilibriaVariation N K ≤ 1 := by
  have hm_pos : (0 : ℝ) < N.numSpecies := by exact_mod_cast N.numSpecies_pos
  have hacr_nonneg : (0 : ℝ) ≤ N.numACRSpecies K := Nat.cast_nonneg _
  rw [equilibriaVariation_def, div_le_one hm_pos]
  linarith

/-- **Proposition 5.1.1 (i)**: For a positively equilibrated system (`E_+(N, K) ≠ ∅`),
`v_+(N, K) = 0` if and only if `E_+(N, K)` has a unique element (`Subsingleton`). -/
theorem equilibriaVariation_eq_zero_iff {S : Type*} [Fintype S] (N : ReactionNetwork S)
    {K : (S → ℝ) → ↥N.reactions → ℝ} (hne : (N.posEquilibria K).Nonempty) :
    equilibriaVariation N K = 0 ↔ (N.posEquilibria K).Subsingleton := by
  classical
  have hm_pos : (0 : ℝ) < N.numSpecies := by exact_mod_cast N.numSpecies_pos
  have hle : N.numACRSpecies K ≤ N.numSpecies := N.numACRSpecies_le_numSpecies K
  rw [equilibriaVariation_def, div_eq_zero_iff]
  have hdiff_iff : (N.numSpecies : ℝ) - (N.numACRSpecies K : ℝ) = 0 ↔
      N.numACRSpecies K = N.numSpecies := by
    constructor
    · intro h
      have hcast : (N.numACRSpecies K : ℝ) = N.numSpecies := by linarith
      exact Nat.cast_injective hcast
    · intro h; simp [h]
  rw [or_iff_left hm_pos.ne', hdiff_iff, ReactionNetwork.numACRSpecies_def,
    ReactionNetwork.numSpecies_def]
  have hfilt_iff :
      (@Finset.filter S (fun X ↦ N.HasACR K X) (Classical.decPred _) Finset.univ).card =
      Fintype.card S ↔ ∀ X : S, N.HasACR K X := by
    constructor
    · intro hcard X
      have heq : @Finset.filter S (fun X ↦ N.HasACR K X) (Classical.decPred _) Finset.univ =
          Finset.univ :=
        Finset.eq_univ_of_card _ hcard
      have hmem :
          X ∈ @Finset.filter S (fun X ↦ N.HasACR K X) (Classical.decPred _) Finset.univ := by
        rw [heq]; exact Finset.mem_univ X
      exact (@Finset.mem_filter S (fun X ↦ N.HasACR K X) (Classical.decPred _) _ _).mp hmem |>.2
    · intro hall
      have heq : @Finset.filter S (fun X ↦ N.HasACR K X) (Classical.decPred _) Finset.univ =
          Finset.univ := by
        ext X
        exact ⟨fun _ ↦ Finset.mem_univ X,
          fun hX ↦ (@Finset.mem_filter S _ (Classical.decPred _) _ _).mpr ⟨hX, hall X⟩⟩
      rw [heq, Finset.card_univ]
  rw [hfilt_iff]
  constructor
  · intro hall x hx y hy
    ext X
    exact (hall X).2 x hx y hy
  · intro hsub X
    exact ⟨hne, fun x hx y hy ↦ congrFun (hsub hx hy) X⟩

/-- **Proposition 5.1.1 (ii)**: `v_+(N, K) = 1` if and only if `(N, K)` has no ACR species. -/
theorem equilibriaVariation_eq_one_iff {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (K : (S → ℝ) → ↥N.reactions → ℝ) :
    equilibriaVariation N K = 1 ↔ ∀ X : S, ¬ N.HasACR K X := by
  classical
  have hm_pos : (0 : ℝ) < N.numSpecies := by exact_mod_cast N.numSpecies_pos
  rw [equilibriaVariation_def, div_eq_one_iff_eq hm_pos.ne']
  have h0_iff : (N.numSpecies : ℝ) - (N.numACRSpecies K : ℝ) = N.numSpecies ↔
      N.numACRSpecies K = 0 := by
    constructor
    · intro h
      have h0 : (N.numACRSpecies K : ℝ) = 0 := by linarith
      exact Nat.cast_eq_zero.mp h0
    · intro h; simp [h]
  rw [h0_iff, ReactionNetwork.numACRSpecies_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- **Corollary 5.1.1 (a)**: If `(N, K)` is multistationary, then `1 / m ≤ v_+(N, K)`. In
particular, `v_+(N, K) = 0` implies `(N, K)` is monostationary. -/
theorem one_div_numSpecies_le_equilibriaVariation_of_isMultistationary
    {S : Type*} [Fintype S] {N : ReactionNetwork S}
    {K : (S → ℝ) → ↥N.reactions → ℝ} (hmulti : N.IsMultistationary K) :
    1 / (N.numSpecies : ℝ) ≤ equilibriaVariation N K := by
  have hm_pos : (0 : ℝ) < N.numSpecies := by exact_mod_cast N.numSpecies_pos
  have hnot_sub : ¬ (N.posEquilibria K).Subsingleton := by
    intro hsub
    obtain ⟨x₁, hx₁, x₂, hx₂, hne, _⟩ := hmulti
    exact hne (hsub hx₁ hx₂)
  obtain ⟨x₁, hx₁, _⟩ := hmulti
  have hne : (N.posEquilibria K).Nonempty := ⟨x₁, hx₁⟩
  have hne0 : equilibriaVariation N K ≠ 0 :=
    mt (equilibriaVariation_eq_zero_iff N hne).mp hnot_sub
  have hle : N.numACRSpecies K ≤ N.numSpecies := N.numACRSpecies_le_numSpecies K
  have hlt : N.numACRSpecies K < N.numSpecies := by
    refine lt_of_le_of_ne hle fun heq ↦ hne0 ?_
    rw [equilibriaVariation_def, heq, sub_self, zero_div]
  have h1 : (1 : ℝ) ≤ (N.numSpecies : ℝ) - (N.numACRSpecies K : ℝ) := by
    have hnat : N.numACRSpecies K + 1 ≤ N.numSpecies := hlt
    have hcast : (N.numACRSpecies K : ℝ) + 1 ≤ N.numSpecies := by exact_mod_cast hnat
    linarith
  rw [equilibriaVariation_def]
  exact div_le_div_of_nonneg_right h1 hm_pos.le

/-- **Corollary 5.1.1 (a) (monostationary case)**: Zero equilibria variation forces
monostationarity. -/
theorem isMonostationary_of_equilibriaVariation_eq_zero
    {S : Type*} [Fintype S] {N : ReactionNetwork S}
    {K : (S → ℝ) → ↥N.reactions → ℝ} (hv0 : equilibriaVariation N K = 0) :
    N.IsMonostationary K := by
  intro hmulti
  have hm_pos : (0 : ℝ) < N.numSpecies := by exact_mod_cast N.numSpecies_pos
  have hle := one_div_numSpecies_le_equilibriaVariation_of_isMultistationary hmulti
  rw [hv0] at hle
  have hpos : 0 < 1 / (N.numSpecies : ℝ) := div_pos one_pos hm_pos
  linarith

/-- **Corollary 5.1.1 (b)**: If `N` is an open network (`S = ℝ^S`), `E_+(N, K) ≠ ∅`, and
`0 < v_+(N, K)`, then `(N, K)` is multistationary. -/
theorem isMultistationary_of_isOpenNetwork_of_equilibriaVariation_pos
    {S : Type*} [Fintype S] {N : ReactionNetwork S} (hopen : N.IsOpenNetwork)
    {K : (S → ℝ) → ↥N.reactions → ℝ} (hne : (N.posEquilibria K).Nonempty)
    (hv_pos : 0 < equilibriaVariation N K) :
    N.IsMultistationary K := by
  have hnot_sub : ¬ (N.posEquilibria K).Subsingleton := by
    intro hsub
    have hv0 := (equilibriaVariation_eq_zero_iff N hne).mpr hsub
    linarith
  rw [Set.Subsingleton] at hnot_sub
  push Not at hnot_sub
  obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := hnot_sub
  refine ⟨x₁, hx₁, x₂, hx₂, hxne, ?_⟩
  rw [hopen]
  exact Submodule.mem_top

/-- **Proposition 5.1.2**: For a multistationary rank-one kinetic system `(N, K)` and any nonzero
vector `v ∈ N.stoichSubspace` (such as a basis vector of `S`),
`1 / m ≤ |supp v| / m ≤ v_+(N, K)`. -/
theorem card_support_div_numSpecies_le_equilibriaVariation_of_isMultistationary
    {S : Type*} [Fintype S] {N : ReactionNetwork S} (hrank : N.rank = 1)
    {K : (S → ℝ) → ↥N.reactions → ℝ} (hmulti : N.IsMultistationary K)
    {v : S → ℝ} (hv_mem : v ∈ N.stoichSubspace) (hv_ne : v ≠ 0) :
    1 / (N.numSpecies : ℝ) ≤
      (((@Finset.filter S (fun s : S ↦ v s ≠ 0) (Classical.decPred _) Finset.univ).card) : ℝ) /
        (N.numSpecies : ℝ) ∧
    (((@Finset.filter S (fun s : S ↦ v s ≠ 0) (Classical.decPred _) Finset.univ).card) : ℝ) /
        (N.numSpecies : ℝ) ≤
      equilibriaVariation N K := by
  have hm_pos : (0 : ℝ) < N.numSpecies := by exact_mod_cast N.numSpecies_pos
  let suppFin : Finset S := @Finset.filter S (fun s : S ↦ v s ≠ 0) (Classical.decPred _) Finset.univ
  have hsupp_ne : suppFin.Nonempty := by
    by_contra hemp
    have hemp' : ∀ s ∈ Finset.univ, ¬ (v s ≠ 0) :=
      (@Finset.filter_eq_empty_iff S (fun s : S ↦ v s ≠ 0) (Classical.decPred _) _).mp
        (Finset.not_nonempty_iff_eq_empty.mp hemp)
    exact hv_ne (funext fun s ↦ by simpa using hemp' s (Finset.mem_univ s))
  have h1_le_supp : (1 : ℝ) ≤ suppFin.card := by
    exact_mod_cast hsupp_ne.card_pos
  have hacr_le : N.numACRSpecies K ≤ N.numSpecies - suppFin.card :=
    numACRSpecies_le_sub_card_support hrank hmulti hv_mem
  have hsupp_le_m : suppFin.card ≤ N.numSpecies := by
    rw [ReactionNetwork.numSpecies_def]
    exact Finset.card_le_card (@Finset.filter_subset S _ (Classical.decPred _) Finset.univ)
  have hcast_le : (suppFin.card : ℝ) ≤ (N.numSpecies : ℝ) - (N.numACRSpecies K : ℝ) := by
    have hnat : N.numACRSpecies K + suppFin.card ≤ N.numSpecies := by omega
    have hcast : (N.numACRSpecies K : ℝ) + (suppFin.card : ℝ) ≤ N.numSpecies := by
      exact_mod_cast hnat
    linarith
  refine ⟨div_le_div_of_nonneg_right h1_le_supp hm_pos.le, ?_⟩
  rw [equilibriaVariation_def]
  exact div_le_div_of_nonneg_right hcast_le hm_pos.le

/-! ### 2. Transformed Equilibria Difference Space (Definitions 5.1.2–5.1.3, Proposition 5.1.3) -/

/-- **Definition 5.1.3 (difference set)**: `Δ_φ Y = {φ(x) - φ(x') | x, x' ∈ Y}` for a scalar map
`φ : ℝ → ℝ` applied componentwise. -/
@[expose] def transformedEquilibriaDiffSet {S : Type*} (φ : ℝ → ℝ) (Y : Set (S → ℝ)) :
    Set (S → ℝ) :=
  {d : S → ℝ | ∃ x ∈ Y, ∃ x' ∈ Y, d = fun s ↦ φ (x s) - φ (x' s)}

/-- **Definition 5.1.3 (difference space)**: `⟨Δ_φ Y⟩ = span_ℝ(Δ_φ Y)`. -/
@[expose] def transformedEquilibriaDiffSubspace {S : Type*} (φ : ℝ → ℝ) (Y : Set (S → ℝ)) :
    Submodule ℝ (S → ℝ) :=
  Submodule.span ℝ (transformedEquilibriaDiffSet φ Y)

/-- **Hernandez–Mendoza (Proposition 6 of [13])**: For any map `φ : ℝ → ℝ` (in particular, any
map injective on `(0, ∞)`), `m_ACR ≤ m - dim ⟨Δ_φ E_+(N, K)⟩`. -/
theorem numACRSpecies_le_sub_finrank_diffSubspace
    {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (K : (S → ℝ) → ↥N.reactions → ℝ) (φ : ℝ → ℝ) :
    N.numACRSpecies K ≤
      N.numSpecies -
        Module.finrank ℝ (transformedEquilibriaDiffSubspace φ (N.posEquilibria K)) := by
  classical
  let acrSet : Finset S := Finset.univ.filter fun X ↦ N.HasACR K X
  let W : Submodule ℝ (S → ℝ) :=
    Submodule.span ℝ ((fun X : S ↦ (Pi.single (M := fun _ : S ↦ ℝ) X (1 : ℝ))) '' (acrSet : Set S))
  have horth : transformedEquilibriaDiffSubspace φ (N.posEquilibria K) ≤ stdOrtho W := by
    rw [transformedEquilibriaDiffSubspace, Submodule.span_le]
    rintro _ ⟨x, hx, x', hx', rfl⟩
    change (fun s ↦ φ (x s) - φ (x' s)) ∈ stdOrtho W
    rw [mem_stdOrtho_iff]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨X, hX, rfl⟩ := hu
      have hacr : N.HasACR K X := (Finset.mem_filter.mp hX).2
      have hxeq : x X = x' X := hacr.2 x hx x' hx'
      rw [Finset.sum_eq_single X
        (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs])
        (fun h ↦ absurd (Finset.mem_univ X) h)]
      simp [hxeq]
    | zero => simp
    | add a b _ _ ha hb => simp [add_mul, Finset.sum_add_distrib, ha, hb]
    | smul c a _ ha => simp [mul_assoc, ← Finset.mul_sum, ha]
  have hli :
      LinearIndependent ℝ (fun X : ↥acrSet ↦ Pi.single (M := fun _ : S ↦ ℝ) X.1 (1 : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc X
    have hX := congrFun hc X.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hX
    rw [Finset.sum_eq_single X
      (fun Y _ hY ↦ by
        simp [Pi.single_eq_of_ne (show X.1 ≠ Y.1 from fun h ↦ hY (Subtype.ext h.symm))])
      (fun h ↦ absurd (Finset.mem_univ X) h)] at hX
    simpa using hX
  have hW_eq : W = Submodule.span ℝ (Set.range fun X : ↥acrSet ↦
      Pi.single (M := fun _ : S ↦ ℝ) X.1 (1 : ℝ)) :=
    congrArg (Submodule.span ℝ) (Set.image_eq_range _ (acrSet : Set S))
  have hfinW : Module.finrank ℝ W = acrSet.card := by
    rw [hW_eq, finrank_span_eq_card hli, Fintype.card_coe]
  have hdim_sum := finrank_add_finrank_stdOrtho W
  have hfin_diff : Module.finrank ℝ (transformedEquilibriaDiffSubspace φ (N.posEquilibria K)) ≤
      Module.finrank ℝ (stdOrtho W) := Submodule.finrank_mono horth
  rw [ReactionNetwork.numACRSpecies_def, ReactionNetwork.numSpecies_def]
  change acrSet.card ≤ Fintype.card S - _
  omega

/-- **Proposition 5.1.3**: For any kinetic system `(N, K)` and any map `φ : ℝ → ℝ`,
`dim ⟨Δ_φ E_+(N, K)⟩ / m ≤ v_+(N, K)`. -/
theorem finrank_diffSubspace_div_numSpecies_le_equilibriaVariation
    {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (K : (S → ℝ) → ↥N.reactions → ℝ) (φ : ℝ → ℝ) :
    (Module.finrank ℝ (transformedEquilibriaDiffSubspace φ (N.posEquilibria K)) : ℝ) /
      (N.numSpecies : ℝ) ≤ equilibriaVariation N K := by
  have hm_pos : (0 : ℝ) < N.numSpecies := by exact_mod_cast N.numSpecies_pos
  have hle := numACRSpecies_le_sub_finrank_diffSubspace N K φ
  have hfin_le : Module.finrank ℝ (transformedEquilibriaDiffSubspace φ (N.posEquilibria K)) ≤
      N.numSpecies := by
    simpa [ReactionNetwork.numSpecies_def, Module.finrank_pi] using
      Submodule.finrank_le (transformedEquilibriaDiffSubspace φ (N.posEquilibria K))
  have hcast : (Module.finrank ℝ (transformedEquilibriaDiffSubspace φ (N.posEquilibria K)) : ℝ) ≤
      (N.numSpecies : ℝ) - (N.numACRSpecies K : ℝ) := by
    have hnat : N.numACRSpecies K +
        Module.finrank ℝ (transformedEquilibriaDiffSubspace φ (N.posEquilibria K)) ≤
        N.numSpecies := by omega
    have hc : (N.numACRSpecies K : ℝ) +
        (Module.finrank ℝ (transformedEquilibriaDiffSubspace φ (N.posEquilibria K)) : ℝ) ≤
        N.numSpecies := by exact_mod_cast hnat
    linarith
  rw [equilibriaVariation_def]
  exact div_le_div_of_nonneg_right hcast hm_pos.le

end EquilibriaVariationCore

/-! ### 3. PLP and Deficiency-Zero PL-RDK Equilibria Variation Bounds (Section 5.2) -/

section PLPBounds

/-- For any PLP kinetic system `(N, K)` with flux subspace `P_E`,
`1 - dim P_E / m ≤ v_+(N, K)`. -/
theorem one_sub_finrank_div_le_equilibriaVariation_of_isPLP
    {S : Type*} [Fintype S] (N : ReactionNetwork S)
    {K : (S → ℝ) → ↥N.reactions → ℝ} {P_E : Submodule ℝ (S → ℝ)}
    (hplp : N.IsPLP K P_E) :
    1 - (Module.finrank ℝ P_E : ℝ) / (N.numSpecies : ℝ) ≤ equilibriaVariation N K := by
  have hm_pos : (0 : ℝ) < N.numSpecies := by exact_mod_cast N.numSpecies_pos
  have hacr : (N.numACRSpecies K : ℝ) ≤ Module.finrank ℝ P_E := by
    exact_mod_cast N.numACRSpecies_le_finrank_of_isPLP hplp
  rw [equilibriaVariation_def, sub_div, div_self hm_pos.ne']
  have hdiv : (N.numACRSpecies K : ℝ) / (N.numSpecies : ℝ) ≤
      (Module.finrank ℝ P_E : ℝ) / (N.numSpecies : ℝ) :=
    div_le_div_of_nonneg_right hacr hm_pos.le
  linarith

/-- For any weakly reversible, deficiency-zero PL-RDK system `(N, K)` with `E_+(N, K) ≠ ∅`,
`1 - s̃ / m ≤ v_+(N, K)` where `s̃ = dim S̃` is the kinetic rank. -/
theorem one_sub_kineticRank_div_le_equilibriaVariation_of_isWeaklyReversible_deficiencyZero_plRdk
    {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (hwr : N.IsWeaklyReversible) (hδ : N.deficiency = 0)
    (K : PowerLawKinetics N) (hrdk : K.IsReactantDetermined)
    (hne : (N.posEquilibria K.rate).Nonempty) :
    1 - (Module.finrank ℝ (K.kineticSubspace hwr.isCycleTerminal) : ℝ) / (N.numSpecies : ℝ) ≤
      equilibriaVariation N K.rate :=
  one_sub_finrank_div_le_equilibriaVariation_of_isPLP N
    (N.isPLP_of_isWeaklyReversible_deficiencyZero_plRdk hwr hδ K hrdk hne)

end PLPBounds

/-! ### 4. Equilibria Variation of Independent Subnetworks (Section 5.3) -/

section SubnetworkVariation

/-- **Proposition 5.3.1 (active-species containment and unique subnetwork ACR count `m'_{ACR}`)**:
Every ACR species of an embedded subnetwork lies in the active species set `S'`, and the embedded
and non-embedded subnetworks have the exact same number of ACR species. -/
theorem numACRSpecies_embeddedSubnetwork_eq_nonEmbedded
    {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (R' : Finset ((S → ℕ) × (S → ℕ))) (hsub : R' ⊆ N.reactions) (hne : R'.Nonempty)
    (K' : (S → ℝ) → ↥(N.embeddedSubnetwork R' hsub hne).reactions → ℝ)
    (K_non : (ReactionNetwork.ActiveSpecies R' → ℝ) →
      ↥(N.nonEmbeddedSubnetwork R' hsub hne).reactions → ℝ)
    (hdep : ∀ x y : S → ℝ, (∀ s ∈ ReactionNetwork.activeSpeciesSet R', x s = y s) →
      K' x = K' y)
    (hmatch : ∀ (x : S → ℝ) (r : ↥(N.embeddedSubnetwork R' hsub hne).reactions),
      K' x r = K_non (fun s ↦ x s.1)
        ⟨(ReactionNetwork.restrictComplex R' r.1.1, ReactionNetwork.restrictComplex R' r.1.2),
          (N.mem_nonEmbeddedSubnetwork_reactions hsub hne).mpr ⟨r.1, r.2, rfl⟩⟩) :
    let N_emb := N.embeddedSubnetwork R' hsub hne
    let N_non := N.nonEmbeddedSubnetwork R' hsub hne
    let _ : Fintype (ReactionNetwork.ActiveSpecies R') := Fintype.ofFinite _
    (∀ X : S, N_emb.HasACR K' X → X ∈ ReactionNetwork.activeSpeciesSet R') ∧
      N_emb.numACRSpecies K' = N_non.numACRSpecies K_non := by
  classical
  intro N_emb N_non instF
  refine ⟨fun X hX ↦ N.mem_activeSpeciesSet_of_hasACR_embeddedSubnetwork R' hsub hne K' hdep hX, ?_⟩
  rw [ReactionNetwork.numACRSpecies_def, ReactionNetwork.numACRSpecies_def]
  refine Finset.card_bij (fun X hX ↦
    ⟨X, N.mem_activeSpeciesSet_of_hasACR_embeddedSubnetwork R' hsub hne K' hdep
      ((Finset.mem_filter.mp hX).2)⟩) ?_ ?_ ?_
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    exact (N.hasACR_embeddedSubnetwork_iff_nonEmbedded R' hsub hne K' K_non hmatch _).mp hX
  · intro X₁ _ X₂ _ h
    exact congrArg Subtype.val h
  · intro ⟨X, hX⟩ hXacr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hXacr
    refine ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact (N.hasACR_embeddedSubnetwork_iff_nonEmbedded
      R' hsub hne K' K_non hmatch ⟨X, hX⟩).mpr hXacr

/-- **Proposition 5.3.2 (i)**: For any nonempty subnetwork `R' ⊆ N.reactions` whose restricted
kinetics `K'` agrees with the non-embedded kinetics `K_non` on the active species `S'`, the number
of non-ACR species in the embedded subnetwork decomposes as
`m - m'_{ACR} = (m' - m'_{ACR}) + (m - m')`. -/
theorem numNonACRSpecies_embeddedSubnetwork_eq
    {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (R' : Finset ((S → ℕ) × (S → ℕ))) (hsub : R' ⊆ N.reactions) (hne : R'.Nonempty)
    (K' : (S → ℝ) → ↥(N.embeddedSubnetwork R' hsub hne).reactions → ℝ)
    (K_non : (ReactionNetwork.ActiveSpecies R' → ℝ) →
      ↥(N.nonEmbeddedSubnetwork R' hsub hne).reactions → ℝ)
    (hdep : ∀ x y : S → ℝ, (∀ s ∈ ReactionNetwork.activeSpeciesSet R', x s = y s) →
      K' x = K' y)
    (hmatch : ∀ (x : S → ℝ) (r : ↥(N.embeddedSubnetwork R' hsub hne).reactions),
      K' x r = K_non (fun s ↦ x s.1)
        ⟨(ReactionNetwork.restrictComplex R' r.1.1, ReactionNetwork.restrictComplex R' r.1.2),
          (N.mem_nonEmbeddedSubnetwork_reactions hsub hne).mpr ⟨r.1, r.2, rfl⟩⟩) :
    let N_emb := N.embeddedSubnetwork R' hsub hne
    let N_non := N.nonEmbeddedSubnetwork R' hsub hne
    let _ : Fintype (ReactionNetwork.ActiveSpecies R') := Fintype.ofFinite _
    (N_emb.numSpecies : ℤ) - (N_emb.numACRSpecies K' : ℤ) =
      ((N_non.numSpecies : ℤ) - (N_non.numACRSpecies K_non : ℤ)) +
        ((N_emb.numSpecies : ℤ) - (N_non.numSpecies : ℤ)) := by
  intro N_emb N_non instF
  have hacr_eq : N_emb.numACRSpecies K' = N_non.numACRSpecies K_non :=
    (numACRSpecies_embeddedSubnetwork_eq_nonEmbedded N R' hsub hne K' K_non hdep hmatch).2
  rw [hacr_eq]
  ring

/-- **Proposition 5.3.2 (ii)**: Under the same hypotheses, the embedded equilibria variation
`ṽ_+(N', K')` and non-embedded equilibria variation `v_+(N', K')` satisfy
`0 ≤ ṽ_+(N', K') - v_+(N', K') ≤ (m - m') / m`. -/
theorem equilibriaVariation_embeddedSubnetwork_sub_nonEmbedded_bounds
    {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (R' : Finset ((S → ℕ) × (S → ℕ))) (hsub : R' ⊆ N.reactions) (hne : R'.Nonempty)
    (K' : (S → ℝ) → ↥(N.embeddedSubnetwork R' hsub hne).reactions → ℝ)
    (K_non : (ReactionNetwork.ActiveSpecies R' → ℝ) →
      ↥(N.nonEmbeddedSubnetwork R' hsub hne).reactions → ℝ)
    (hdep : ∀ x y : S → ℝ, (∀ s ∈ ReactionNetwork.activeSpeciesSet R', x s = y s) →
      K' x = K' y)
    (hmatch : ∀ (x : S → ℝ) (r : ↥(N.embeddedSubnetwork R' hsub hne).reactions),
      K' x r = K_non (fun s ↦ x s.1)
        ⟨(ReactionNetwork.restrictComplex R' r.1.1, ReactionNetwork.restrictComplex R' r.1.2),
          (N.mem_nonEmbeddedSubnetwork_reactions hsub hne).mpr ⟨r.1, r.2, rfl⟩⟩) :
    let N_emb := N.embeddedSubnetwork R' hsub hne
    let N_non := N.nonEmbeddedSubnetwork R' hsub hne
    let _ : Fintype (ReactionNetwork.ActiveSpecies R') := Fintype.ofFinite _
    0 ≤ equilibriaVariation N_emb K' - equilibriaVariation N_non K_non ∧
      equilibriaVariation N_emb K' - equilibriaVariation N_non K_non ≤
        ((N.numSpecies : ℝ) - (N_non.numSpecies : ℝ)) / (N.numSpecies : ℝ) := by
  classical
  intro N_emb N_non instF
  have hm_pos : (0 : ℝ) < N.numSpecies := by exact_mod_cast N.numSpecies_pos
  have hm'_pos : (0 : ℝ) < N_non.numSpecies := by exact_mod_cast N_non.numSpecies_pos
  have hm_eq : N_emb.numSpecies = N.numSpecies := rfl
  have hm'_le_m : N_non.numSpecies ≤ N.numSpecies := by
    rw [ReactionNetwork.numSpecies_def, ReactionNetwork.numSpecies_def]
    exact Fintype.card_subtype_le _
  have hacr_eq : N_emb.numACRSpecies K' = N_non.numACRSpecies K_non :=
    (numACRSpecies_embeddedSubnetwork_eq_nonEmbedded N R' hsub hne K' K_non hdep hmatch).2
  have hacr_nonneg : (0 : ℝ) ≤ N_non.numACRSpecies K_non := Nat.cast_nonneg _
  have hacr_le_m' : (N_non.numACRSpecies K_non : ℝ) ≤ N_non.numSpecies := by
    exact_mod_cast N_non.numACRSpecies_le_numSpecies K_non
  have hm'_le_m_real : (N_non.numSpecies : ℝ) ≤ N.numSpecies := by exact_mod_cast hm'_le_m
  have hm_diff_nonneg : (0 : ℝ) ≤ (N.numSpecies : ℝ) - (N_non.numSpecies : ℝ) := by linarith
  have hdiff_id : equilibriaVariation N_emb K' - equilibriaVariation N_non K_non =
      (N_non.numACRSpecies K_non : ℝ) * ((N.numSpecies : ℝ) - (N_non.numSpecies : ℝ)) /
        ((N.numSpecies : ℝ) * (N_non.numSpecies : ℝ)) := by
    rw [equilibriaVariation_def, equilibriaVariation_def, hm_eq, hacr_eq]
    field_simp [hm_pos.ne', hm'_pos.ne']
    ring
  refine ⟨?_, ?_⟩
  · rw [hdiff_id]
    exact div_nonneg (mul_nonneg hacr_nonneg hm_diff_nonneg) (mul_pos hm_pos hm'_pos).le
  · rw [hdiff_id, div_le_div_iff₀ (mul_pos hm_pos hm'_pos) hm_pos]
    calc
      (N_non.numACRSpecies K_non : ℝ) * ((N.numSpecies : ℝ) - (N_non.numSpecies : ℝ)) *
          (N.numSpecies : ℝ)
          ≤ (N_non.numSpecies : ℝ) * ((N.numSpecies : ℝ) - (N_non.numSpecies : ℝ)) *
              (N.numSpecies : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hacr_le_m' hm_diff_nonneg) hm_pos.le
      _ = ((N.numSpecies : ℝ) - (N_non.numSpecies : ℝ)) *
            ((N.numSpecies : ℝ) * (N_non.numSpecies : ℝ)) := by ring

/-- **Proposition 5.3.3**: For any independent reaction decomposition `D` of `N` and any component
`i`, if `E_+(N, K) ≠ ∅`, then `v_+(N, K) ≤ ṽ_+(N_i, K_i)`. -/
theorem equilibriaVariation_le_embeddedSubnetwork_of_isIndependent
    {S : Type*} [Fintype S] (N : ReactionNetwork S)
    {ι : Type*} [Fintype ι] (D : N.ReactionDecomposition ι) (hInd : D.IsIndependent)
    {K : (S → ℝ) → ↥N.reactions → ℝ} (hne : (N.posEquilibria K).Nonempty) (i : ι) :
    equilibriaVariation N K ≤
      equilibriaVariation (N.embeddedSubnetwork (D.part i) (D.subset i) (D.nonempty i))
        (fun x r ↦ K x ⟨r.1, D.subset i r.2⟩) := by
  classical
  let N_i := N.embeddedSubnetwork (D.part i) (D.subset i) (D.nonempty i)
  let K_i : (S → ℝ) → ↥N_i.reactions → ℝ := fun x r ↦ K x ⟨r.1, D.subset i r.2⟩
  have hm_pos : (0 : ℝ) < N.numSpecies := by exact_mod_cast N.numSpecies_pos
  have hsub_eq : N.posEquilibria K ⊆ N_i.posEquilibria K_i := by
    rw [N.posEquilibria_eq_iInter_of_isIndependent D hInd K]
    exact Set.iInter_subset _ i
  have hacr_mono : N_i.numACRSpecies K_i ≤ N.numACRSpecies K := by
    rw [ReactionNetwork.numACRSpecies_def, ReactionNetwork.numACRSpecies_def]
    refine Finset.card_le_card fun X hX ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    exact ⟨hne, fun x hx y hy ↦ hX.2 x (hsub_eq hx) y (hsub_eq hy)⟩
  have hcast : (N_i.numACRSpecies K_i : ℝ) ≤ N.numACRSpecies K := by exact_mod_cast hacr_mono
  have hm_eq : N_i.numSpecies = N.numSpecies := rfl
  rw [equilibriaVariation_def, equilibriaVariation_def, hm_eq]
  exact div_le_div_of_nonneg_right (by linarith) hm_pos.le

end SubnetworkVariation

end Papers.arxiv_2304_03611
