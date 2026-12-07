module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Abolpour, MohammadJavad Salehi, Antti
   Tölli, "Cache-Aided Communications in MISO Networks with Dynamic User Behavior",
   arXiv:2310.13298 (v2), https://arxiv.org/abs/2310.13298. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2310_13298.SystemModel

/-!
# Coded-Caching Elevation Processes, Downlink Delivery Strategies, and SIC-Free Splitting

This module formalizes the two coded-caching (CC) downlink transmission strategies and the
successive-interference-cancellation-free (SIC-free) sub-transmission splitting scheme for
cache-aided multi-input single-output (MISO) networks with dynamic user behavior under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2310.13298».windowIndicesR`, `Papers.«arxiv-2310.13298».windowIndicesS`,
  `Papers.«arxiv-2310.13298».windowUsersR`, `Papers.«arxiv-2310.13298».windowUsersS`: sliding-window
  elevation sets $\mathcal{R}_{p,j}$ and $\mathcal{S}_{p,j}$ for the first transmission strategy.
* `Papers.«arxiv-2310.13298».card_windowIndicesR`,
  `Papers.«arxiv-2310.13298».card_windows_containing_index`,
  `Papers.«arxiv-2310.13298».card_windowUsersR`,
  `Papers.«arxiv-2310.13298».card_windows_containing_user`: exact window cardinality $\min(\delta_p,
  \beta)$ and the sliding-window regularity property that every user index in $\{1, \dots,
  \delta_p\}$ appears in $\mathcal{R}_{p,j}$ and $\mathcal{S}_{p,j}$ for $\beta$ window positions
  $j \in \{1, \dots, \phi_p\}$.
* `Papers.«arxiv-2310.13298».profileSubsetsM`, `Papers.«arxiv-2310.13298».card_profileSubsetsM`,
  `Papers.«arxiv-2310.13298».card_profileSubsetsM_containing`: secondary profile selection family
  $\mathcal{M}_r$ of cardinality $\binom{P - r}{Q - 1}$ and profile inclusion multiplicity
  $\binom{P - r - 1}{Q - 2}$.
* `Papers.«arxiv-2310.13298».servedProfileSetA`, `Papers.«arxiv-2310.13298».servedUsersA`,
  `Papers.«arxiv-2310.13298».interferingUsersA`, `Papers.«arxiv-2310.13298».transmissionVectorA`,
  `Papers.«arxiv-2310.13298».strategyA_cache_and_zf_decoding`: served user set
  $\mathcal{T}_{\mathsf{A}}$, zero-forcing nulling set $\mathcal{G}_k^\Lambda$, downlink
  transmission vector $\mathbf{x}_{\mathsf{A}}$, and physical-layer cache cancellation plus
  zero-forcing decoding theorem.
* `Papers.«arxiv-2310.13298».paddedUserAt`, `Papers.«arxiv-2310.13298».paddedUsersY`,
  `Papers.«arxiv-2310.13298».card_paddedUsersY`,
  `Papers.«arxiv-2310.13298».countP_isNone_paddedUsersY`,
  `Papers.«arxiv-2310.13298».windowIndicesE`, `Papers.«arxiv-2310.13298».windowUsersE`,
  `Papers.«arxiv-2310.13298».card_windowUsersE`,
  `Papers.«arxiv-2310.13298».realUsersE`: phantom-padded profile multisets $\mathcal{Y}_r$ (with
  `none` representing the phantom user $f^*$) and circularly shifted $\theta$-windows
  $\mathcal{E}_r^m$ for the second transmission strategy.
* `Papers.«arxiv-2310.13298».profileSubsetsI`, `Papers.«arxiv-2310.13298».tupleFamilyB`,
  `Papers.«arxiv-2310.13298».activeSlotIndicesK`, `Papers.«arxiv-2310.13298».indicatorIPlus`,
  `Papers.«arxiv-2310.13298».remainingProfilesSorted`,
  `Papers.«arxiv-2310.13298».strategyBRealIndices`, `Papers.«arxiv-2310.13298».strategyBIPlus`,
  `Papers.«arxiv-2310.13298».activeUsersC`, `Papers.«arxiv-2310.13298».interferingUsersB`,
  `Papers.«arxiv-2310.13298».transmissionVectorB`: secondary profile selection sets
  $\mathcal{I}_c^r$, sorted remaining profiles $\overline{\mathcal{P}}_r$, tuple family
  $\mathcal{B}$ of size $\nu_2$ with profile multiplicity $\nu_1$, shifted repetition slots
  $\mathcal{K}_{r,s}^{m,u}$, canonical activity indicator $I^+$, active user groups
  $\mathcal{C}(n) \setminus \{f^*\}$, interfering sets $\mathcal{H}_k^\Lambda$, and downlink
  transmission vector $\mathbf{x}_{\mathsf{B}}$.
* `Papers.«arxiv-2310.13298».desiredSubpacketProfilesA`,
  `Papers.«arxiv-2310.13298».card_desiredSubpacketProfilesA`,
  `Papers.«arxiv-2310.13298».transmissionVectorASicFree`,
  `Papers.«arxiv-2310.13298».sum_transmissionVectorASicFree_eq_transmissionVectorA`,
  `Papers.«arxiv-2310.13298».strategyA_sicFree_single_stream_decoding`: SIC-free sub-transmission
  vectors $\mathbf{x}_{\mathsf{A}}^j$, additive decomposition $\mathbf{x}_{\mathsf{A}} =
  \sum_{j=1}^{\nu_2} \mathbf{x}_{\mathsf{A}}^j$, and single-stream interference-free decoding
  without successive interference cancellation.
* `Papers.«arxiv-2310.13298».fig3_elevation_verification`,
  `Papers.«arxiv-2310.13298».example1_elevation_verification`,
  `Papers.«arxiv-2310.13298».example2_elevation_verification`,
  `Papers.«arxiv-2310.13298».example3_sicFree_verification`: concrete verifications of all worked
  illustrations and examples.

## Source correspondence

* Section III-A (`\label{subsection: Strategy A}`), equations (2)–(6) (`\label{eq: Rp final}`,
  `\label{eq: Rpj}`, `\label{eq: Spj}`, `\label{eq: Mfinal}`, `\label{eq: Tfinal}`,
  `\label{eq: x A}`): `windowIndicesR`, `windowIndicesS`, `windowUsersR`, `windowUsersS`,
  `card_windowIndicesR`, `card_windows_containing_index`, `profileSubsetsM`,
  `card_profileSubsetsM`, `card_profileSubsetsM_containing`, `servedProfileSetA`, `servedUsersA`,
  `interferingUsersA`, `transmissionVectorA`, `strategyA_cache_and_zf_decoding`.
* Figure 3 (`\label{fig: simple exmp}`) & Example 1 (`\label{exmp: Strategy A}`,
  `\label{eq: x1 A}`): `fig3_elevation_verification`, `example1_elevation_verification`.
* Section III-B (`\label{subsection: strategy B}`), equations (7)–(11) (`\label{eq: erm}`,
  `\label{eq: Icr non-int}`, `\label{eq: Krsmu}`, `\label{eq: x B}`) & Example 2
  (`\label{exmp: Strategy B}`): `paddedUserAt`, `paddedUsersY`, `windowIndicesE`,
  `card_windowIndicesE`, `card_shifts_containing_indexE`, `windowUsersE`, `realUsersE`,
  `profileSubsetsI`, `card_profileSubsetsI`, `tupleFamilyB`, `card_tupleFamilyB`,
  `card_tupleFamilyB_containing`, `activeSlotIndicesK`, `card_activeSlotIndicesK`,
  `indicatorIPlus`, `remainingProfilesSorted`, `strategyBRealIndices`, `strategyBIPlus`,
  `activeUsersC`, `interferingUsersB`, `transmissionVectorB`, `example2_elevation_verification`.
* Section IV (`\label{sec: sic-free}`), equations (12)–(13) (`\label{eq: x A sic-free}`,
  `\label{eq: x B sic-free}`) & Example 3: `desiredSubpacketProfilesA`,
  `card_desiredSubpacketProfilesA`, `transmissionVectorASicFree`,
  `sum_transmissionVectorASicFree_eq_transmissionVectorA`,
  `strategyA_sicFree_single_stream_decoding`, `desiredSubpacketProfilesB`,
  `card_desiredSubpacketProfilesB`, `transmissionVectorBSicFree`, `example3_sicFree_verification`.
-/

@[expose] public section

namespace Papers.arxiv_2310_13298

/-! ### First Transmission Strategy: Sliding-Window Elevation and Signal Delivery -/

/-- The 1-indexed sliding window of user indices in $\{1, \dots, \delta\}$ for window position $j$
under spatial multiplexing parameter $\beta$: equal to the full index set $\{1, \dots, \delta\}$
when $\delta \le \beta$, and equal to the $\beta$ circularly shifted indices
$\{\mathrm{oneMod}(i + j - 1, \delta) : 1 \le i \le \beta\}$ when $\delta > \beta$. -/
def windowIndicesR (δ β j : ℕ) : Finset ℕ :=
  if δ ≤ β then Finset.Icc 1 δ
  else (Finset.Icc 1 β).image (fun i ↦ oneMod (i + (j - 1)) δ)

/-- Definitional unfolding of `windowIndicesR`. -/
lemma windowIndicesR_def (δ β j : ℕ) :
    windowIndicesR δ β j =
      if δ ≤ β then Finset.Icc 1 δ
      else (Finset.Icc 1 β).image (fun i ↦ oneMod (i + (j - 1)) δ) := rfl

/-- When $\delta \le \beta$, every window `windowIndicesR δ β j` equals `Finset.Icc 1 δ`. -/
lemma windowIndicesR_of_le {δ β : ℕ} (h : δ ≤ β) (j : ℕ) :
    windowIndicesR δ β j = Finset.Icc 1 δ := by
  simp [windowIndicesR, h]

/-- When $\beta < \delta$, `windowIndicesR δ β j` consists of $\beta$ circularly shifted indices
modulo $\delta$. -/
lemma windowIndicesR_of_lt {δ β : ℕ} (h : β < δ) (j : ℕ) :
    windowIndicesR δ β j = (Finset.Icc 1 β).image (fun i ↦ oneMod (i + (j - 1)) δ) := by
  simp [windowIndicesR, not_le_of_gt h]

/-- For 1-indexed window positions $j \ge 1$ and $\beta < \delta$, `windowIndicesR δ β j` equals the
image of `Finset.Icc 1 β` under `i ↦ oneMod (i + j - 1) δ`. -/
lemma windowIndicesR_of_lt_of_pos {δ β j : ℕ} (h : β < δ) (hj : 1 ≤ j) :
    windowIndicesR δ β j = (Finset.Icc 1 β).image (fun i ↦ oneMod (i + j - 1) δ) := by
  rw [windowIndicesR_of_lt h]
  refine Finset.image_congr (fun i _ ↦ ?_)
  congr 1
  omega

/-- Every index in `windowIndicesR δ β j` lies in the closed interval `Finset.Icc 1 δ`. -/
lemma windowIndicesR_subset_Icc {δ β j : ℕ} :
    windowIndicesR δ β j ⊆ Finset.Icc 1 δ := by
  rw [windowIndicesR_def]
  split_ifs with h
  · exact Finset.Subset.rfl
  · have hδ : 0 < δ := by omega
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact oneMod_mem_Icc hδ

/-- Every sliding window `windowIndicesR δ β j` has exact cardinality $\min(\delta, \beta)$. -/
theorem card_windowIndicesR (δ β j : ℕ) :
    (windowIndicesR δ β j).card = min δ β := by
  rw [windowIndicesR_def]
  split_ifs with h
  · rw [Nat.card_Icc, Nat.add_sub_cancel, min_eq_left h]
  · have hβ : β ≤ δ := le_of_not_ge h
    rw [card_image_oneMod_shift_Icc hβ (j - 1), min_eq_right hβ]

/-- Equalized sliding window of user indices for window position $j$: equal to
`windowIndicesR δ β j` for $1 \le j \le \max(\beta, \delta)$ and empty for $j > \max(\beta,
\delta)$. -/
def windowIndicesS (δ β j : ℕ) : Finset ℕ :=
  if 1 ≤ j ∧ j ≤ max β δ then windowIndicesR δ β j else ∅

/-- Definitional unfolding of `windowIndicesS`. -/
lemma windowIndicesS_def (δ β j : ℕ) :
    windowIndicesS δ β j =
      if 1 ≤ j ∧ j ≤ max β δ then windowIndicesR δ β j else ∅ := rfl

/-- Within the active window range $1 \le j \le \max(\beta, \delta)$, `windowIndicesS δ β j`
coincides with `windowIndicesR δ β j`. -/
lemma windowIndicesS_of_mem_Icc {δ β j : ℕ} (hj : j ∈ Finset.Icc 1 (max β δ)) :
    windowIndicesS δ β j = windowIndicesR δ β j := by
  simp [windowIndicesS, Finset.mem_Icc.mp hj]

/-- Beyond the active window count $\phi_p = \max(\beta, \delta_p)$, `windowIndicesS δ β j` is the
empty set. -/
lemma windowIndicesS_eq_empty_of_gt {δ β j : ℕ} (hj : max β δ < j) :
    windowIndicesS δ β j = ∅ := by
  rw [windowIndicesS_def, ite_eq_right_iff]
  omega

/-- Every index in `windowIndicesS δ β j` lies in `Finset.Icc 1 δ`. -/
lemma windowIndicesS_subset_Icc {δ β j : ℕ} :
    windowIndicesS δ β j ⊆ Finset.Icc 1 δ := by
  rw [windowIndicesS_def]
  split_ifs
  · exact windowIndicesR_subset_Icc
  · exact Finset.empty_subset _

/-- Every user index $l \in \{1, \dots, \delta\}$ appears in `windowIndicesR δ β j` for
$\beta$ window positions $j \in \{1, \dots, \max(\beta, \delta)\}$. -/
theorem card_windows_containing_index {δ β l : ℕ} (hl : l ∈ Finset.Icc 1 δ) :
    ((Finset.Icc 1 (max β δ)).filter (fun j ↦ l ∈ windowIndicesR δ β j)).card = β := by
  by_cases h : δ ≤ β
  · have hmax : max β δ = β := max_eq_left h
    rw [hmax]
    have hfilter :
        (Finset.Icc 1 β).filter (fun j ↦ l ∈ windowIndicesR δ β j) = Finset.Icc 1 β := by
      rw [Finset.filter_eq_self]
      intro j _
      rw [windowIndicesR_of_le h]
      exact hl
    rw [hfilter, Nat.card_Icc, Nat.add_sub_cancel]
  · have hlt : β < δ := not_le.mp h
    have hβ : β ≤ δ := le_of_lt hlt
    have hmax : max β δ = δ := max_eq_right hβ
    rw [hmax]
    rcases Finset.mem_Icc.mp hl with ⟨hl1, hlδ⟩
    have hδ : 0 < δ := lt_of_lt_of_le Nat.zero_lt_one (le_trans hl1 hlδ)
    let f : ℕ → ℕ := fun i ↦ ((l - 1 + (δ - (i - 1))) % δ) + 1
    have hf_mod : ∀ i ∈ Finset.Icc 1 β, ((i - 1) + (f i - 1)) % δ = l - 1 := by
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hiβ⟩
      dsimp [f]
      rw [Nat.add_mod_mod]
      have hsum : (i - 1) + (l - 1 + (δ - (i - 1))) = (l - 1) + δ := by omega
      have hlt_l : l - 1 < δ := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_l]
    have hf_oneMod : ∀ i ∈ Finset.Icc 1 β, oneMod (i + (f i - 1)) δ = l := by
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
      rw [oneMod_eq_of_pos hδ]
      have hsub : i + (f i - 1) - 1 = (i - 1) + (f i - 1) := by omega
      rw [hsub, hf_mod i hi]
      omega
    have hbij :
        (Finset.Icc 1 β).card =
          ((Finset.Icc 1 δ).filter (fun j ↦ l ∈ windowIndicesR δ β j)).card := by
      refine Finset.card_bij (fun i _ ↦ f i) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hfi_lt : (l - 1 + (δ - (i - 1))) % δ < δ := Nat.mod_lt _ hδ
        refine ⟨⟨by dsimp [f]; omega, by dsimp [f]; omega⟩, ?_⟩
        rw [windowIndicesR_of_lt hlt]
        exact Finset.mem_image.mpr ⟨i, hi, hf_oneMod i hi⟩
      · intro i₁ hi₁ i₂ hi₂ hfeq
        rcases Finset.mem_Icc.mp hi₁ with ⟨hi₁1, hi₁β⟩
        rcases Finset.mem_Icc.mp hi₂ with ⟨hi₂1, hi₂β⟩
        have hmod : ((i₁ - 1) + (f i₁ - 1)) % δ = ((i₂ - 1) + (f i₁ - 1)) % δ := by
          rw [hf_mod i₁ hi₁, ← hf_mod i₂ hi₂, hfeq]
        have hfin :
            (⟨i₁ - 1, by omega⟩ : Fin δ) = ⟨i₂ - 1, by omega⟩ :=
          circularShift_val_injective hδ (f i₁ - 1) hmod
        have heq : i₁ - 1 = i₂ - 1 := Fin.mk.inj_iff.mp hfin
        omega
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_Icc, windowIndicesR_of_lt hlt, Finset.mem_image] at hj
        rcases hj with ⟨⟨hj1, hjδ⟩, i, hi, hij⟩
        refine ⟨i, hi, ?_⟩
        rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
        have hj_mod : ((j - 1) + (i - 1)) % δ = ((f i - 1) + (i - 1)) % δ := by
          rw [add_comm (j - 1) (i - 1), add_comm (f i - 1) (i - 1), hf_mod i hi]
          have h1 := congrArg (· - 1) hij
          rw [oneMod_sub_one_eq hδ] at h1
          have hsub : i + (j - 1) - 1 = (i - 1) + (j - 1) := by omega
          rwa [hsub] at h1
        have hfi_lt : f i - 1 < δ := by
          dsimp [f]
          exact Nat.mod_lt _ hδ
        have hfin :
            (⟨j - 1, by omega⟩ : Fin δ) = ⟨f i - 1, hfi_lt⟩ :=
          circularShift_val_injective hδ (i - 1) hj_mod
        have heq : j - 1 = f i - 1 := Fin.mk.inj_iff.mp hfin
        have hfi_pos : 1 ≤ f i := by dsimp [f]; omega
        omega
    rw [← hbij, Nat.card_Icc, Nat.add_sub_cancel]

/-- Concrete user sliding window $\mathcal{R}_{p,j}$ obtained by indexing the CC profile users via
$v : \mathbb{N} \to \mathrm{User}$ over `windowIndicesR δ β j`. -/
def windowUsersR {User : Type*} [DecidableEq User] (v : ℕ → User) (δ β j : ℕ) : Finset User :=
  (windowIndicesR δ β j).image v

/-- Definitional unfolding of `windowUsersR`. -/
lemma windowUsersR_def {User : Type*} [DecidableEq User] (v : ℕ → User) (δ β j : ℕ) :
    windowUsersR v δ β j = (windowIndicesR δ β j).image v := rfl

/-- Equalized concrete user sliding window $\mathcal{S}_{p,j}$ obtained by indexing the CC profile
users via $v : \mathbb{N} \to \mathrm{User}$ over `windowIndicesS δ β j`. -/
def windowUsersS {User : Type*} [DecidableEq User] (v : ℕ → User) (δ β j : ℕ) : Finset User :=
  (windowIndicesS δ β j).image v

/-- Definitional unfolding of `windowUsersS`. -/
lemma windowUsersS_def {User : Type*} [DecidableEq User] (v : ℕ → User) (δ β j : ℕ) :
    windowUsersS v δ β j = (windowIndicesS δ β j).image v := rfl

/-- When the user indexing $v$ is injective on $\{1, \dots, \delta\}$, every window
$\mathcal{R}_{p,j}$ has exact cardinality $\min(\delta, \beta)$. -/
theorem card_windowUsersR {User : Type*} [DecidableEq User] {v : ℕ → User} {δ β : ℕ}
    (hinj : Set.InjOn v (Finset.Icc 1 δ : Set ℕ)) (j : ℕ) :
    (windowUsersR v δ β j).card = min δ β := by
  rw [windowUsersR, Finset.card_image_of_injOn, card_windowIndicesR]
  exact hinj.mono (Finset.coe_subset.mpr windowIndicesR_subset_Icc)

/-- When the user indexing $v$ is injective on $\{1, \dots, \delta\}$, every CC user $v(l)$ with
$l \in \{1, \dots, \delta\}$ belongs to $\mathcal{S}_{p,j}$ for $\beta$ window positions
$j \in \{1, \dots, \max(\beta, \delta)\}$. -/
theorem card_windows_containing_user {User : Type*} [DecidableEq User] {v : ℕ → User}
    {δ β l : ℕ} (hinj : Set.InjOn v (Finset.Icc 1 δ : Set ℕ)) (hl : l ∈ Finset.Icc 1 δ) :
    ((Finset.Icc 1 (max β δ)).filter (fun j ↦ v l ∈ windowUsersS v δ β j)).card = β := by
  have hfilter :
      (Finset.Icc 1 (max β δ)).filter (fun j ↦ v l ∈ windowUsersS v δ β j) =
        (Finset.Icc 1 (max β δ)).filter (fun j ↦ l ∈ windowIndicesR δ β j) := by
    refine Finset.filter_congr (fun j hj ↦ ?_)
    rw [windowUsersS, windowIndicesS_of_mem_Icc hj, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, hvi⟩
      have hi_Icc : i ∈ Finset.Icc 1 δ := windowIndicesR_subset_Icc hi
      have heq : i = l := hinj hi_Icc hl hvi
      rwa [← heq]
    · intro hlR
      exact ⟨l, hlR, rfl⟩
  rw [hfilter, card_windows_containing_index hl]

/-! ### Profile Selection Family $\mathcal{M}_r$ and Transmission Vectors for Strategy A -/

/-- Family $\mathcal{M}_r$ of all $(Q - 1)$-element subsets of $\{r + 1, \dots, P\}$ paired with the
leading profile $r$ in the first transmission strategy. -/
def profileSubsetsM (P Q r : ℕ) : Finset (Finset ℕ) :=
  Finset.powersetCard (Q - 1) (Finset.Icc (r + 1) P)

/-- Definitional unfolding of `profileSubsetsM`. -/
lemma profileSubsetsM_def (P Q r : ℕ) :
    profileSubsetsM P Q r = Finset.powersetCard (Q - 1) (Finset.Icc (r + 1) P) := rfl

/-- Membership characterization for `profileSubsetsM`. -/
@[simp]
lemma mem_profileSubsetsM {P Q r : ℕ} {D : Finset ℕ} :
    D ∈ profileSubsetsM P Q r ↔ D ⊆ Finset.Icc (r + 1) P ∧ D.card = Q - 1 :=
  Finset.mem_powersetCard

/-- The family $\mathcal{M}_r$ has exact cardinality $\binom{P - r}{Q - 1}$. -/
@[simp]
lemma card_profileSubsetsM (P Q r : ℕ) :
    (profileSubsetsM P Q r).card = (P - r).choose (Q - 1) := by
  rw [profileSubsetsM, Finset.card_powersetCard, Nat.card_Icc]
  congr 1
  omega

/-- For $Q \ge 2$ and any profile $p$ satisfying $r < p \le P$, the number of $(Q - 1)$-tuples in
$\mathcal{M}_r$ that contain $p$ equals $\binom{P - r - 1}{Q - 2}$. -/
theorem card_profileSubsetsM_containing {P Q r p : ℕ}
    (hQ : 2 ≤ Q) (hrp : r < p) (hpP : p ≤ P) :
    ((profileSubsetsM P Q r).filter (fun D ↦ p ∈ D)).card = (P - r - 1).choose (Q - 2) := by
  have hp : p ∈ Finset.Icc (r + 1) P := Finset.mem_Icc.mpr ⟨hrp, hpP⟩
  have hbij :
      ((profileSubsetsM P Q r).filter (fun D ↦ p ∈ D)).card =
        (Finset.powersetCard (Q - 2) ((Finset.Icc (r + 1) P).erase p)).card := by
    refine Finset.card_bij (fun D _ ↦ D.erase p) ?_ ?_ ?_
    · intro D hD
      rw [Finset.mem_filter, mem_profileSubsetsM] at hD
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase p hD.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hD.2, hD.1.2]
      omega
    · intro D₁ hD₁ D₂ hD₂ hEq
      rw [Finset.mem_filter] at hD₁ hD₂
      rw [← Finset.insert_erase hD₁.2, ← Finset.insert_erase hD₂.2, hEq]
    · intro T hT
      rw [Finset.mem_powersetCard, Finset.subset_erase] at hT
      refine ⟨insert p T, ?_, Finset.erase_insert hT.1.2⟩
      rw [Finset.mem_filter, mem_profileSubsetsM]
      refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hp, hT.1.1⟩, ?_⟩, Finset.mem_insert_self p T⟩
      rw [Finset.card_insert_of_notMem hT.1.2, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hp, Nat.card_Icc]
  congr 1
  omega

/-- Selected $Q$-profile set $\mathcal{N} = \{r\} \cup \mathcal{D}$ for a leading profile $r$ and
secondary profile tuple $\mathcal{D} \in \mathcal{M}_r$. -/
def servedProfileSetA (r : ℕ) (D : Finset ℕ) : Finset ℕ :=
  insert r D

/-- Definitional unfolding of `servedProfileSetA`. -/
lemma servedProfileSetA_def (r : ℕ) (D : Finset ℕ) :
    servedProfileSetA r D = insert r D := rfl

/-- When $Q \ge 1$ and $\mathcal{D} \in \mathcal{M}_r$, the selected profile set
$\mathcal{N} = \{r\} \cup \mathcal{D}$ has exact cardinality $Q$. -/
lemma card_servedProfileSetA {P Q r : ℕ} {D : Finset ℕ}
    (hQ : 1 ≤ Q) (hD : D ∈ profileSubsetsM P Q r) :
    (servedProfileSetA r D).card = Q := by
  rw [mem_profileSubsetsM] at hD
  have hr : r ∉ D := by
    intro hrD
    have hrIcc := hD.1 hrD
    rw [Finset.mem_Icc] at hrIcc
    omega
  rw [servedProfileSetA, Finset.card_insert_of_notMem hr, hD.2, Nat.sub_add_cancel hQ]

/-- Set of users $\mathcal{T}_{\mathsf{A}} = \bigcup_{p \in \mathcal{N}} \mathcal{S}_{p,c}$
concurrently served during a transmission triple with selected profile set $\mathcal{N}$ and window
index $c$. -/
def servedUsersA {User : Type*} [DecidableEq User]
    (N : Finset ℕ) (S : ℕ → ℕ → Finset User) (c : ℕ) : Finset User :=
  N.biUnion (fun p ↦ S p c)

/-- Definitional unfolding of `servedUsersA`. -/
lemma servedUsersA_def {User : Type*} [DecidableEq User]
    (N : Finset ℕ) (S : ℕ → ℕ → Finset User) (c : ℕ) :
    servedUsersA N S c = N.biUnion (fun p ↦ S p c) := rfl

/-- Set of co-scheduled users
$\mathcal{G}_k^\Lambda = \{j \in \bigcup_{p \in \mathcal{N} \setminus \Lambda} \mathcal{S}_{p,c} :
j \ne k\}$ at which the precoder $\mathbf{w}_k^\Lambda$ nulls interference. -/
def interferingUsersA {User : Type*} [DecidableEq User]
    (N Λ : Finset ℕ) (S : ℕ → ℕ → Finset User) (c : ℕ) (k : User) : Finset User :=
  ((N \ Λ).biUnion (fun p ↦ S p c)).erase k

/-- Definitional unfolding of `interferingUsersA`. -/
lemma interferingUsersA_def {User : Type*} [DecidableEq User]
    (N Λ : Finset ℕ) (S : ℕ → ℕ → Finset User) (c : ℕ) (k : User) :
    interferingUsersA N Λ S c k = ((N \ Λ).biUnion (fun p ↦ S p c)).erase k := rfl

/-- Downlink transmission vector
$\mathbf{x}_{\mathsf{A}} = \sum_{\Lambda \subseteq \mathcal{N}, |\Lambda| = \bar{t}}
\sum_{k \in \bigcup_{p \in \mathcal{N} \setminus \Lambda} \mathcal{S}_{p,c}} W_\Lambda^k
\mathbf{w}_k^\Lambda$ transmitted by the $L$-antenna base station in the first strategy. -/
noncomputable def transmissionVectorA {L : ℕ} {User : Type*} [DecidableEq User]
    (N : Finset ℕ) (tBar : ℕ) (S : ℕ → ℕ → Finset User) (c : ℕ)
    (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L)) (W : Finset ℕ → User → ℂ) :
    EuclideanSpace ℂ (Fin L) :=
  ∑ Λ ∈ Finset.powersetCard tBar N,
    ∑ k ∈ (N \ Λ).biUnion (fun p ↦ S p c), W Λ k • w Λ k

/-- Definitional unfolding of `transmissionVectorA`. -/
lemma transmissionVectorA_def {L : ℕ} {User : Type*} [DecidableEq User]
    (N : Finset ℕ) (tBar : ℕ) (S : ℕ → ℕ → Finset User) (c : ℕ)
    (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L)) (W : Finset ℕ → User → ℂ) :
    transmissionVectorA N tBar S c w W =
      ∑ Λ ∈ Finset.powersetCard tBar N,
        ∑ k ∈ (N \ Λ).biUnion (fun p ↦ S p c), W Λ k • w Λ k := rfl

/-- Physical-layer cache cancellation and zero-forcing decoding for the first transmission strategy:
when user $k_0 \in \mathcal{S}_{p_0,c}$ with profile $p_0 \in \mathcal{N}$ regenerates and subtracts
all cached subpackets (those indexed by $\Lambda \subseteq \mathcal{N}$ with $|\Lambda| = \bar{t}$
and $p_0 \in \Lambda$) from its received downlink signal, and the zero-forcing precoders satisfy
$\langle \mathbf{h}_{k_0}, \mathbf{w}_k^\Lambda \rangle = 0$ whenever $k_0 \in
\mathcal{G}_k^\Lambda$, the residual signal contains only user $k_0$'s own $\nu_2$ desired
subpackets plus noise. -/
theorem strategyA_cache_and_zf_decoding {L : ℕ} {User : Type*} [DecidableEq User]
    (N : Finset ℕ) (tBar : ℕ) (S : ℕ → ℕ → Finset User) (c : ℕ)
    (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L)) (W : Finset ℕ → User → ℂ)
    (h : EuclideanSpace ℂ (Fin L)) (n : ℂ) {p₀ : ℕ} {k₀ : User}
    (hp₀ : p₀ ∈ N) (hk₀ : k₀ ∈ S p₀ c)
    (hzf : ∀ Λ ∈ Finset.powersetCard tBar N,
      ∀ k ∈ (N \ Λ).biUnion (fun p ↦ S p c),
        k₀ ∈ interferingUsersA N Λ S c k → inner ℂ h (w Λ k) = 0) :
    misoReceivedSignal h (transmissionVectorA N tBar S c w W) n -
        (∑ Λ ∈ (Finset.powersetCard tBar N).filter (fun Λ ↦ p₀ ∈ Λ),
          ∑ k ∈ (N \ Λ).biUnion (fun p ↦ S p c), W Λ k * inner ℂ h (w Λ k)) =
      (∑ Λ ∈ Finset.powersetCard tBar (N.erase p₀), W Λ k₀ * inner ℂ h (w Λ k₀)) + n := by
  simp only [misoReceivedSignal_def, transmissionVectorA, inner_sum, inner_smul_right]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.powersetCard tBar N) (fun Λ ↦ p₀ ∈ Λ)]
  have hcancel :
      ((∑ Λ ∈ (Finset.powersetCard tBar N).filter (fun Λ ↦ p₀ ∈ Λ),
          ∑ k ∈ (N \ Λ).biUnion (fun p ↦ S p c), W Λ k * inner ℂ h (w Λ k)) +
        (∑ Λ ∈ (Finset.powersetCard tBar N).filter (fun Λ ↦ p₀ ∉ Λ),
          ∑ k ∈ (N \ Λ).biUnion (fun p ↦ S p c), W Λ k * inner ℂ h (w Λ k))) + n -
        (∑ Λ ∈ (Finset.powersetCard tBar N).filter (fun Λ ↦ p₀ ∈ Λ),
          ∑ k ∈ (N \ Λ).biUnion (fun p ↦ S p c), W Λ k * inner ℂ h (w Λ k)) =
      (∑ Λ ∈ (Finset.powersetCard tBar N).filter (fun Λ ↦ p₀ ∉ Λ),
        ∑ k ∈ (N \ Λ).biUnion (fun p ↦ S p c), W Λ k * inner ℂ h (w Λ k)) + n := by ring
  rw [hcancel]
  congr 1
  have hfilter_eq :
      (Finset.powersetCard tBar N).filter (fun Λ ↦ p₀ ∉ Λ) =
        Finset.powersetCard tBar (N.erase p₀) := by
    ext Λ
    simp [Finset.mem_powersetCard, Finset.subset_erase, and_comm, and_assoc]
  rw [← hfilter_eq]
  refine Finset.sum_congr rfl (fun Λ hΛ ↦ ?_)
  rw [Finset.mem_filter] at hΛ
  have hk₀_mem : k₀ ∈ (N \ Λ).biUnion (fun p ↦ S p c) :=
    Finset.mem_biUnion.mpr ⟨p₀, Finset.mem_sdiff.mpr ⟨hp₀, hΛ.2⟩, hk₀⟩
  refine Finset.sum_eq_single k₀ ?_ (fun hnot ↦ (hnot hk₀_mem).elim)
  intro k hk hne
  have hk₀_interf : k₀ ∈ interferingUsersA N Λ S c k :=
    Finset.mem_erase.mpr ⟨hne.symm, hk₀_mem⟩
  rw [hzf Λ hΛ.1 k hk hk₀_interf, mul_zero]

/-! ### Concrete Verification of the First Strategy Elevation and Delivery Examples -/

/-- User indexing for the $6$-user, $3$-profile elevation illustration with
$\mathcal{V}_1 = \{1, 2, 3\}$, $\mathcal{V}_2 = \{4, 5\}$, and $\mathcal{V}_3 = \{6\}$. -/
def fig3UserAt : ℕ → ℕ → ℕ
  | 1, i => i
  | 2, i => i + 3
  | 3, i => i + 5
  | _, _ => 0

/-- CC profile lengths $(\delta_1, \delta_2, \delta_3) = (3, 2, 1)$ for the $6$-user elevation
illustration. -/
def fig3Delta : ℕ → ℕ
  | 1 => 3
  | 2 => 2
  | 3 => 1
  | _ => 0

/-- Equalized sliding windows $\mathcal{S}_{p,c}$ for the $6$-user elevation illustration with
$\beta = 2$. -/
def fig3WindowS (p c : ℕ) : Finset ℕ :=
  windowUsersS (fig3UserAt p) (fig3Delta p) 2 c

/-- Verification of all elevated windows $\mathcal{S}_{p,c}$ and served user sets
$\mathcal{T}_{\mathsf{A}_1} = \{1, 2, 4, 5, 6\}$,
$\mathcal{T}_{\mathsf{A}_2} = \{2, 3, 4, 5, 6\}$, and
$\mathcal{T}_{\mathsf{A}_3} = \{3, 1\}$ for the $6$-user, $3$-profile configuration
($\mathcal{V}_1 = \{1, 2, 3\}$, $\mathcal{V}_2 = \{4, 5\}$, $\mathcal{V}_3 = \{6\}$,
$\beta = 2$, $\hat{\eta} = 3$, $Q = 3$). -/
theorem fig3_elevation_verification :
    fig3WindowS 1 1 = {1, 2} ∧
      fig3WindowS 1 2 = {2, 3} ∧
      fig3WindowS 1 3 = {3, 1} ∧
      fig3WindowS 2 1 = {4, 5} ∧
      fig3WindowS 2 2 = {4, 5} ∧
      fig3WindowS 2 3 = ∅ ∧
      fig3WindowS 3 1 = {6} ∧
      fig3WindowS 3 2 = {6} ∧
      fig3WindowS 3 3 = ∅ ∧
      servedUsersA {1, 2, 3} fig3WindowS 1 = {1, 2, 4, 5, 6} ∧
      servedUsersA {1, 2, 3} fig3WindowS 2 = {2, 3, 4, 5, 6} ∧
      servedUsersA {1, 2, 3} fig3WindowS 3 = {3, 1} := by
  decide

/-- User indexing for the $12$-user, $3$-profile dynamic setup where
$\mathcal{V}_1 = \{1, 2, 3, 4\}$, $\mathcal{V}_2 = \{6, 7, 8, 9\}$, and
$\mathcal{V}_3 = \{10, 11, 12\}$ (with user $5$ relegated to the unicast delivery step). -/
def example1UserAt : ℕ → ℕ → ℕ
  | 1, i => i
  | 2, i => i + 5
  | 3, i => i + 9
  | _, _ => 0

/-- CC profile lengths $(\delta_1, \delta_2, \delta_3) = (4, 4, 3)$ for the $12$-user setup with
$\hat{\eta} = 4$. -/
def example1Delta : ℕ → ℕ
  | 1 => 4
  | 2 => 4
  | 3 => 3
  | _ => 0

/-- Equalized sliding windows $\mathcal{S}_{p,c}$ for the $12$-user setup under the first strategy
with $\beta = 3$. -/
def example1WindowS (p c : ℕ) : Finset ℕ :=
  windowUsersS (example1UserAt p) (example1Delta p) 3 c

/-- Verification of the subpacket count $S_{\mathrm{A}} = 3$, all elevated windows
$\mathcal{S}_{1,c}, \mathcal{S}_{2,c}, \mathcal{S}_{3,c}$ ($c \in \{1, 2, 3, 4\}$), profile
selection family $\mathcal{M}_1 = \{\{2, 3\}\}$, and served user set
$\mathcal{T}_{\mathsf{A}_\circ} = \{1, 2, 3, 6, 7, 8, 10, 11, 12\}$ for the $12$-user setup
($P = 3, \bar{t} = 1, \alpha = 6, \beta = 3, \hat{\eta} = 4, Q = 3$). -/
theorem example1_elevation_verification :
    subpacketsPerMiniFileA 3 1 3 3 = 3 ∧
      example1WindowS 1 1 = {1, 2, 3} ∧
      example1WindowS 1 2 = {2, 3, 4} ∧
      example1WindowS 1 3 = {3, 4, 1} ∧
      example1WindowS 1 4 = {4, 1, 2} ∧
      example1WindowS 2 1 = {6, 7, 8} ∧
      example1WindowS 2 2 = {7, 8, 9} ∧
      example1WindowS 2 3 = {8, 9, 6} ∧
      example1WindowS 2 4 = {9, 6, 7} ∧
      example1WindowS 3 1 = {10, 11, 12} ∧
      example1WindowS 3 2 = {10, 11, 12} ∧
      example1WindowS 3 3 = {10, 11, 12} ∧
      example1WindowS 3 4 = ∅ ∧
      profileSubsetsM 3 3 1 = {{2, 3}} ∧
      servedUsersA (servedProfileSetA 1 {2, 3}) example1WindowS 1 =
        {1, 2, 3, 6, 7, 8, 10, 11, 12} := by
  decide

/-! ### Second Transmission Strategy: Phantom Padding, Circular Windows & Tuple Families -/

/-- Element $\mathcal{Y}_r(i)$ of the phantom-padded profile user list of length $\hat{\eta}$:
returns `some (v i)` for real users $1 \le i \le \delta_r$ and `none` (representing the phantom
user $f^*$) for $\delta_r < i \le \hat{\eta}$. -/
def paddedUserAt {User : Type*} (v : ℕ → User) (δ : ℕ) (i : ℕ) : Option User :=
  if 1 ≤ i ∧ i ≤ δ then some (v i) else none

/-- Definitional unfolding of `paddedUserAt`. -/
lemma paddedUserAt_def {User : Type*} (v : ℕ → User) (δ : ℕ) (i : ℕ) :
    paddedUserAt v δ i = if 1 ≤ i ∧ i ≤ δ then some (v i) else none := rfl

/-- For indices $i \in \{1, \dots, \delta\}$, `paddedUserAt v δ i` is the real user `some (v i)`. -/
lemma paddedUserAt_of_mem_Icc {User : Type*} (v : ℕ → User) {δ i : ℕ}
    (hi : i ∈ Finset.Icc 1 δ) :
    paddedUserAt v δ i = some (v i) := by
  simp [paddedUserAt, Finset.mem_Icc.mp hi]

/-- For indices $i > \delta$, `paddedUserAt v δ i` is the phantom user `none`. -/
lemma paddedUserAt_of_gt {User : Type*} (v : ℕ → User) {δ i : ℕ} (hi : δ < i) :
    paddedUserAt v δ i = none := by
  rw [paddedUserAt_def, ite_eq_right_iff]
  omega

/-- Multiset of real and phantom users $\mathcal{Y}_r$ across the $\hat{\eta}$ positions
$\{1, \dots, \hat{\eta}\}$, preserving repeated phantom users `none` ($f^*$) with multiplicity. -/
def paddedUsersY {User : Type*}
    (v : ℕ → User) (δ ηHat : ℕ) : Multiset (Option User) :=
  (Finset.Icc 1 ηHat).val.map (paddedUserAt v δ)

/-- Definitional unfolding of `paddedUsersY`. -/
lemma paddedUsersY_def {User : Type*}
    (v : ℕ → User) (δ ηHat : ℕ) :
    paddedUsersY v δ ηHat = (Finset.Icc 1 ηHat).val.map (paddedUserAt v δ) := rfl

/-- The phantom-padded user multiset `paddedUsersY v δ ηHat` has total cardinality $\hat{\eta}$. -/
theorem card_paddedUsersY {User : Type*} (v : ℕ → User) (δ ηHat : ℕ) :
    (paddedUsersY v δ ηHat).card = ηHat := by
  rw [paddedUsersY, Multiset.card_map, ← Finset.card_def, Nat.card_Icc, Nat.add_sub_cancel]

/-- When $\delta \le \hat{\eta}$, the phantom user `none` appears $\hat{\eta} - \delta$ times in
`paddedUsersY v δ ηHat`. -/
theorem countP_isNone_paddedUsersY {User : Type*} (v : ℕ → User) {δ ηHat : ℕ} (hδ : δ ≤ ηHat) :
    (paddedUsersY v δ ηHat).countP (fun x ↦ x.isNone = true) = ηHat - δ := by
  rw [paddedUsersY, Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def]
  have hfilter :
      (Finset.Icc 1 ηHat).filter (fun i ↦ (paddedUserAt v δ i).isNone = true) =
        Finset.Icc (δ + 1) ηHat := by
    ext i
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
    dsimp only [paddedUserAt]
    split_ifs <;> simp <;> omega
  rw [hfilter, Nat.card_Icc]
  omega

/-- The 1-indexed circularly shifted $\theta$-element index window
$\{\mathrm{oneMod}(i + m, \hat{\eta}) : 0 \le i < \theta\}$ of $\{1, \dots, \hat{\eta}\}$ defining
$\mathcal{E}_r^m$ for shift index $m \in \{1, \dots, \hat{\eta}\}$. -/
def windowIndicesE (ηHat θ m : ℕ) : Finset ℕ :=
  (Finset.range θ).image (fun i ↦ oneMod (i + 1 + (m - 1)) ηHat)

/-- Definitional unfolding of `windowIndicesE`. -/
lemma windowIndicesE_def (ηHat θ m : ℕ) :
    windowIndicesE ηHat θ m =
      (Finset.range θ).image (fun i ↦ oneMod (i + 1 + (m - 1)) ηHat) := rfl

/-- For 1-indexed shift indices $m \ge 1$, `windowIndicesE ηHat θ m` coincides with the image of
`Finset.range θ` under `i ↦ oneMod (i + m) ηHat`. -/
lemma windowIndicesE_eq_of_pos (ηHat θ : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    windowIndicesE ηHat θ m = (Finset.range θ).image (fun i ↦ oneMod (i + m) ηHat) := by
  rw [windowIndicesE_def]
  refine Finset.image_congr (fun i _ ↦ ?_)
  congr 1
  omega

/-- Reformulation of `windowIndicesE ηHat θ m` as the image of `Finset.Icc 1 θ` under
`i ↦ oneMod (i + (m - 1)) ηHat`. -/
lemma windowIndicesE_eq_image_Icc (ηHat θ m : ℕ) :
    windowIndicesE ηHat θ m = (Finset.Icc 1 θ).image (fun i ↦ oneMod (i + (m - 1)) ηHat) := by
  ext x
  simp only [windowIndicesE, Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i + 1, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨j, ⟨hj1, hjθ⟩, rfl⟩
    refine ⟨j - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel hj1]

/-- For $\theta \le \hat{\eta}$, every circularly shifted window `windowIndicesE ηHat θ m` has exact
cardinality $\theta$. -/
theorem card_windowIndicesE {ηHat θ : ℕ} (hθ : θ ≤ ηHat) (m : ℕ) :
    (windowIndicesE ηHat θ m).card = θ := by
  rw [windowIndicesE_eq_image_Icc, card_image_oneMod_shift_Icc hθ (m - 1)]

/-- Every index in `windowIndicesE ηHat θ m` lies in `Finset.Icc 1 ηHat` when $\hat{\eta} > 0$. -/
lemma windowIndicesE_subset_Icc {ηHat θ m : ℕ} (hη : 0 < ηHat) :
    windowIndicesE ηHat θ m ⊆ Finset.Icc 1 ηHat := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  exact oneMod_mem_Icc hη

/-- When $\theta \le \hat{\eta}$, `windowIndicesE ηHat θ m` coincides with
`windowIndicesR ηHat θ m`. -/
lemma windowIndicesE_eq_windowIndicesR {ηHat θ : ℕ} (hθ : θ ≤ ηHat) (m : ℕ) :
    windowIndicesE ηHat θ m = windowIndicesR ηHat θ m := by
  rcases lt_or_eq_of_le hθ with hlt | rfl
  · rw [windowIndicesR_of_lt hlt, windowIndicesE_eq_image_Icc]
  · rw [windowIndicesR_of_le le_rfl]
    rcases Nat.eq_zero_or_pos θ with rfl | hpos
    · simp [windowIndicesE]
    · refine Finset.eq_of_subset_of_card_le (windowIndicesE_subset_Icc hpos) ?_
      rw [card_windowIndicesE le_rfl m, Nat.card_Icc, Nat.add_sub_cancel]

/-- For $\theta \le \hat{\eta}$, every position $idx \in \{1, \dots, \hat{\eta}\}$ belongs to
`windowIndicesE ηHat θ m` for $\theta$ circular shift indices $m \in \{1, \dots, \hat{\eta}\}$. -/
theorem card_shifts_containing_indexE {ηHat θ idx : ℕ}
    (hθ : θ ≤ ηHat) (hidx : idx ∈ Finset.Icc 1 ηHat) :
    ((Finset.Icc 1 ηHat).filter (fun m ↦ idx ∈ windowIndicesE ηHat θ m)).card = θ := by
  have hmax : max θ ηHat = ηHat := max_eq_right hθ
  have hrew :
      (Finset.Icc 1 ηHat).filter (fun m ↦ idx ∈ windowIndicesE ηHat θ m) =
        (Finset.Icc 1 (max θ ηHat)).filter (fun m ↦ idx ∈ windowIndicesR ηHat θ m) := by
    rw [hmax]
    refine Finset.filter_congr (fun m _ ↦ ?_)
    rw [windowIndicesE_eq_windowIndicesR hθ m]
  rw [hrew, card_windows_containing_index hidx]

/-- Circularly shifted $\theta$-user multiset $\mathcal{E}_r^m$ of $\mathcal{Y}_r$ (preserving
both real users `some u` and repeated phantom users `none` ($f^*$) with multiplicity). -/
def windowUsersE {User : Type*}
    (v : ℕ → User) (δ ηHat θ m : ℕ) : Multiset (Option User) :=
  (windowIndicesE ηHat θ m).val.map (paddedUserAt v δ)

/-- Definitional unfolding of `windowUsersE`. -/
lemma windowUsersE_def {User : Type*}
    (v : ℕ → User) (δ ηHat θ m : ℕ) :
    windowUsersE v δ ηHat θ m = (windowIndicesE ηHat θ m).val.map (paddedUserAt v δ) := rfl

/-- For $\theta \le \hat{\eta}$, the circularly shifted window multiset `windowUsersE v δ ηHat θ m`
has exact cardinality $\theta$. -/
theorem card_windowUsersE {User : Type*} (v : ℕ → User) (δ : ℕ) {ηHat θ : ℕ}
    (hθ : θ ≤ ηHat) (m : ℕ) :
    (windowUsersE v δ ηHat θ m).card = θ := by
  rw [windowUsersE, Multiset.card_map, ← Finset.card_def, card_windowIndicesE hθ m]

/-- The set of real users $\mathcal{E}_r^m \setminus \{f^*\}$ contained in the circularly shifted
$\theta$-window $\mathcal{E}_r^m$. -/
def realUsersE {User : Type*} [DecidableEq User]
    (v : ℕ → User) (δ ηHat θ m : ℕ) : Finset User :=
  ((windowIndicesE ηHat θ m).filter (fun i ↦ i ≤ δ)).image v

/-- Definitional unfolding of `realUsersE`. -/
lemma realUsersE_def {User : Type*} [DecidableEq User]
    (v : ℕ → User) (δ ηHat θ m : ℕ) :
    realUsersE v δ ηHat θ m =
      ((windowIndicesE ηHat θ m).filter (fun i ↦ i ≤ δ)).image v := rfl

/-- Family $\mathcal{I}_c^r$ of $(Q - 2)$-element subsets chosen from the sorted remaining profiles
$\{\overline{\mathcal{P}}_r(c + 1), \dots, \overline{\mathcal{P}}_r(P - 1)\}$ in the second
transmission strategy. -/
def profileSubsetsI (P Q c : ℕ) (Pbar : ℕ → ℕ) : Finset (Finset ℕ) :=
  Finset.powersetCard (Q - 2) ((Finset.Icc (c + 1) (P - 1)).image Pbar)

/-- Definitional unfolding of `profileSubsetsI`. -/
lemma profileSubsetsI_def (P Q c : ℕ) (Pbar : ℕ → ℕ) :
    profileSubsetsI P Q c Pbar =
      Finset.powersetCard (Q - 2) ((Finset.Icc (c + 1) (P - 1)).image Pbar) := rfl

/-- When $c \ge 1$ and the remaining-profile enumeration $\overline{\mathcal{P}}_r$ is injective on
$\{c + 1, \dots, P - 1\}$, the family $\mathcal{I}_c^r$ has exact cardinality
$\binom{P - c - 1}{Q - 2}$. -/
theorem card_profileSubsetsI {P Q c : ℕ} {Pbar : ℕ → ℕ}
    (hc : 1 ≤ c) (hinj : Set.InjOn Pbar (Finset.Icc (c + 1) (P - 1) : Set ℕ)) :
    (profileSubsetsI P Q c Pbar).card = (P - c - 1).choose (Q - 2) := by
  rw [profileSubsetsI, Finset.card_powersetCard, Finset.card_image_of_injOn hinj, Nat.card_Icc]
  congr 1
  omega

/-- Family $\mathcal{B}$ of all $(Q - \bar{t} - 1)$-element subsets of the $(Q - 1)$-element
secondary profile set $S_{\mathrm{sec}} = \{\bar{\delta}_c\} \cup \mathcal{I}_c^r(l)$ in the second
transmission strategy. -/
def tupleFamilyB (tBar Q : ℕ) (Ssec : Finset ℕ) : Finset (Finset ℕ) :=
  Finset.powersetCard (Q - tBar - 1) Ssec

/-- Definitional unfolding of `tupleFamilyB`. -/
lemma tupleFamilyB_def (tBar Q : ℕ) (Ssec : Finset ℕ) :
    tupleFamilyB tBar Q Ssec = Finset.powersetCard (Q - tBar - 1) Ssec := rfl

/-- For any secondary profile set $S_{\mathrm{sec}}$ of cardinality $Q - 1$, the tuple family
$\mathcal{B}$ has exact cardinality $\nu_2 = \binom{Q - 1}{Q - \bar{t} - 1}$. -/
theorem card_tupleFamilyB {tBar Q : ℕ} {Ssec : Finset ℕ} (hcard : Ssec.card = Q - 1) :
    (tupleFamilyB tBar Q Ssec).card = nu2 Q tBar := by
  rw [tupleFamilyB, Finset.card_powersetCard, hcard, nu2_def]

/-- For $Q \ge \bar{t} + 2$ and any secondary profile set $S_{\mathrm{sec}}$ of cardinality $Q - 1$,
each profile $p \in S_{\mathrm{sec}}$ appears in $\nu_1 = \binom{Q - 2}{Q - \bar{t} - 2}$ tuples of
$\mathcal{B}$. -/
theorem card_tupleFamilyB_containing {tBar Q p : ℕ} {Ssec : Finset ℕ}
    (hQ : tBar + 2 ≤ Q) (hcard : Ssec.card = Q - 1) (hp : p ∈ Ssec) :
    ((tupleFamilyB tBar Q Ssec).filter (fun B ↦ p ∈ B)).card = nu1 Q tBar := by
  have hbij :
      ((tupleFamilyB tBar Q Ssec).filter (fun B ↦ p ∈ B)).card =
        (Finset.powersetCard (Q - tBar - 2) (Ssec.erase p)).card := by
    refine Finset.card_bij (fun B _ ↦ B.erase p) ?_ ?_ ?_
    · intro B hB
      rw [Finset.mem_filter, tupleFamilyB, Finset.mem_powersetCard] at hB
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase p hB.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hB.2, hB.1.2]
      omega
    · intro B₁ hB₁ B₂ hB₂ hEq
      rw [Finset.mem_filter] at hB₁ hB₂
      rw [← Finset.insert_erase hB₁.2, ← Finset.insert_erase hB₂.2, hEq]
    · intro T hT
      rw [Finset.mem_powersetCard, Finset.subset_erase] at hT
      refine ⟨insert p T, ?_, Finset.erase_insert hT.1.2⟩
      rw [Finset.mem_filter, tupleFamilyB, Finset.mem_powersetCard]
      refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hp, hT.1.1⟩, ?_⟩, Finset.mem_insert_self p T⟩
      rw [Finset.card_insert_of_notMem hT.1.2, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hp, hcard, nu1_def]
  rfl

/-- The $\nu_1$ active slot indices in $\{1, \dots, \nu_2\}$ where a user $u \in \mathcal{E}_r^m$ is
present (rather than the phantom user $f^*$) in the circularly shifted sequence
$\mathcal{K}_{r,s}^{m,u}$ after shift $s \in \{1, \dots, \nu_2\}$. -/
def activeSlotIndicesK (ν1 ν2 s : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ν1).image (fun i ↦ oneMod (i + (s - 1)) ν2)

/-- Definitional unfolding of `activeSlotIndicesK`. -/
lemma activeSlotIndicesK_def (ν1 ν2 s : ℕ) :
    activeSlotIndicesK ν1 ν2 s =
      (Finset.Icc 1 ν1).image (fun i ↦ oneMod (i + (s - 1)) ν2) := rfl

/-- For 1-indexed circular shift indices $s \ge 1$, `activeSlotIndicesK ν1 ν2 s` equals the image of
`Finset.Icc 1 ν1` under `i ↦ oneMod (i + s - 1) ν2`. -/
lemma activeSlotIndicesK_eq_of_pos (ν1 ν2 : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    activeSlotIndicesK ν1 ν2 s = (Finset.Icc 1 ν1).image (fun i ↦ oneMod (i + s - 1) ν2) := by
  rw [activeSlotIndicesK_def]
  refine Finset.image_congr (fun i _ ↦ ?_)
  congr 1
  omega

/-- For $\nu_1 \le \nu_2$, every user $u \in \mathcal{E}_r^m$ is active in $\nu_1$ slots out of
$\{1, \dots, \nu_2\}$ under any shift $s$. -/
theorem card_activeSlotIndicesK {ν1 ν2 : ℕ} (hν : ν1 ≤ ν2) (s : ℕ) :
    (activeSlotIndicesK ν1 ν2 s).card = ν1 :=
  card_image_oneMod_shift_Icc hν (s - 1)

/-- Activity indicator $I^+(\bar{\delta}_c, \mathcal{E}_r^m)$ for the second transmission strategy:
equal to $0$ when all users in $\mathcal{E}_r^m$ are phantom users ($\mathcal{E}_r^m \setminus
\{f^*\} = \varnothing$) and the leading secondary profile has CC length $0$, and equal to $1$
otherwise. -/
def indicatorIPlus {User : Type*} (barDeltaLen : ℕ) (realE : Finset User) : ℕ :=
  if realE.card = 0 ∧ barDeltaLen = 0 then 0 else 1

/-- Definitional unfolding of `indicatorIPlus`. -/
lemma indicatorIPlus_def {User : Type*} (barDeltaLen : ℕ) (realE : Finset User) :
    indicatorIPlus barDeltaLen realE =
      if realE.card = 0 ∧ barDeltaLen = 0 then 0 else 1 := rfl

/-- When the leading secondary profile has positive CC length $\delta_{\bar{\delta}_c} > 0$, the
activity indicator $I^+(\bar{\delta}_c, \mathcal{E}_r^m)$ equals $1$. -/
@[simp]
lemma indicatorIPlus_eq_one_of_pos {User : Type*} {barDeltaLen : ℕ}
    (h : 0 < barDeltaLen) (realE : Finset User) :
    indicatorIPlus barDeltaLen realE = 1 := by
  rw [indicatorIPlus, ite_eq_right_iff]
  omega

/-- When $\mathcal{E}_r^m$ contains at least one real user, the activity indicator
$I^+(\bar{\delta}_c, \mathcal{E}_r^m)$ equals $1$. -/
@[simp]
lemma indicatorIPlus_eq_one_of_nonempty {User : Type*} (barDeltaLen : ℕ)
    {realE : Finset User} (h : realE.Nonempty) :
    indicatorIPlus barDeltaLen realE = 1 := by
  have hpos : 0 < realE.card := Finset.card_pos.mpr h
  rw [indicatorIPlus, ite_eq_right_iff]
  omega

/-- Active real user group $\mathcal{C}(n) \setminus \{f^*\}$ in slot $n \in \{1, \dots, \nu_2\}$ of
a transmission quintuple in the second strategy: consists of the real users in $\mathcal{E}_r^m$
(when $n$ is an active slot in `activeSlotIndicesK ν1 ν2 s`) together with the real CC users
$\mathcal{V}_p$ of all profiles $p \in \mathcal{B}(n)$. -/
def activeUsersC {User : Type*} [DecidableEq User]
    (realE : Finset User) (V : ℕ → Finset User) (ν1 ν2 s n : ℕ) (Bn : Finset ℕ) :
    Finset User :=
  (if n ∈ activeSlotIndicesK ν1 ν2 s then realE else ∅) ∪ Bn.biUnion V

/-- Definitional unfolding of `activeUsersC`. -/
lemma activeUsersC_def {User : Type*} [DecidableEq User]
    (realE : Finset User) (V : ℕ → Finset User) (ν1 ν2 s n : ℕ) (Bn : Finset ℕ) :
    activeUsersC realE V ν1 ν2 s n Bn =
      (if n ∈ activeSlotIndicesK ν1 ν2 s then realE else ∅) ∪ Bn.biUnion V := rfl

/-- Interfering user set
$\mathcal{H}_k^\Lambda = \{j \in \mathcal{E}_r^m \cup \bigcup_{p \in \mathcal{B}(n)} \mathcal{V}_p :
j \ne k, f^*\}$ at which the precoder $\mathbf{w}_k^\Lambda$ suppresses interference in the second
transmission strategy. -/
def interferingUsersB {User : Type*} [DecidableEq User]
    (realE : Finset User) (V : ℕ → Finset User) (Bn : Finset ℕ) (k : User) : Finset User :=
  (realE ∪ Bn.biUnion V).erase k

/-- Definitional unfolding of `interferingUsersB`. -/
lemma interferingUsersB_def {User : Type*} [DecidableEq User]
    (realE : Finset User) (V : ℕ → Finset User) (Bn : Finset ℕ) (k : User) :
    interferingUsersB realE V Bn k = (realE ∪ Bn.biUnion V).erase k := rfl

/-- Downlink transmission vector
$\mathbf{x}_{\mathsf{B}} = \sum_{n=1}^{\nu_2} \sum_{k \in \mathcal{C}(n) \setminus \{f^*\}}
W_{\Lambda_n}^k \mathbf{w}_k^{\Lambda_n}$ (where $\Lambda_n = S_{\mathrm{sec}} \setminus
\mathcal{B}(n)$ has cardinality $\bar{t}$) transmitted in the second strategy. -/
noncomputable def transmissionVectorB {L : ℕ} {User : Type*}
    (Ssec : Finset ℕ) (B : ℕ → Finset ℕ) (C : ℕ → Finset User) (ν2 : ℕ)
    (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L)) (W : Finset ℕ → User → ℂ) :
    EuclideanSpace ℂ (Fin L) :=
  ∑ n ∈ Finset.Icc 1 ν2, ∑ k ∈ C n, W (Ssec \ B n) k • w (Ssec \ B n) k

/-- Definitional unfolding of `transmissionVectorB`. -/
lemma transmissionVectorB_def {L : ℕ} {User : Type*}
    (Ssec : Finset ℕ) (B : ℕ → Finset ℕ) (C : ℕ → Finset User) (ν2 : ℕ)
    (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L)) (W : Finset ℕ → User → ℂ) :
    transmissionVectorB Ssec B C ν2 w W =
      ∑ n ∈ Finset.Icc 1 ν2, ∑ k ∈ C n, W (Ssec \ B n) k • w (Ssec \ B n) k := rfl

/-- Real CC user sets $\mathcal{V}_1 = \{1, 2, 3, 4\}$, $\mathcal{V}_2 = \{6, 7, 8, 9\}$, and
$\mathcal{V}_3 = \{10, 11, 12\}$ for the $12$-user dynamic network under the second strategy. -/
def example2UsersV : ℕ → Finset ℕ
  | 1 => {1, 2, 3, 4}
  | 2 => {6, 7, 8, 9}
  | 3 => {10, 11, 12}
  | _ => ∅

/-- Verification of the second transmission strategy on the $12$-user, $3$-profile network
($P = 3, \bar{t} = 1, \alpha = 6, \beta = \hat{\eta} = 4$): residual user count $\theta = 2$,
selected profile count $Q = 3$, subpacket count $S_{\mathrm{B}} = 10$, parameters $\nu_2 = 2$ and
$\nu_1 = 1$, shifted primary window $\mathcal{E}_1^1 = \{1, 2\}$, active user groups
$\mathcal{C}(1) \setminus \{f^*\} = \{1, 2, 6, 7, 8, 9\}$ (with $\Lambda_1 = \{3\}$) and
$\mathcal{C}(2) \setminus \{f^*\} = \{10, 11, 12\}$ (with $\Lambda_2 = \{2\}$), and interfering user
sets $\mathcal{H}_6^3 = \{1, 2, 7, 8, 9\}$ and $\mathcal{H}_{10}^2 = \{1, 2, 11, 12\}$ (with
intra-slot interfering users $(\mathcal{C}(2) \setminus \{f^*\}) \setminus \{10\} = \{11, 12\}$). -/
theorem example2_elevation_verification :
    thetaB 6 4 = 2 ∧
      1 + ceilDiv 6 4 = 3 ∧
      subpacketsPerMiniFileB 3 1 3 6 4 = 10 ∧
      nu2 3 1 = 2 ∧
      nu1 3 1 = 1 ∧
      realUsersE (example1UserAt 1) 4 4 2 1 = {1, 2} ∧
      activeSlotIndicesK 1 2 1 = {1} ∧
      activeUsersC {1, 2} example2UsersV 1 2 1 1 {2} = {1, 2, 6, 7, 8, 9} ∧
      activeUsersC {1, 2} example2UsersV 1 2 1 2 {3} = {10, 11, 12} ∧
      interferingUsersB {1, 2} example2UsersV {2} 6 = {1, 2, 7, 8, 9} ∧
      interferingUsersB {1, 2} example2UsersV {3} 10 = {1, 2, 11, 12} ∧
      (activeUsersC {1, 2} example2UsersV 1 2 1 2 {3}).erase 10 = {11, 12} := by
  decide

/-! ### SIC-Free Data Delivery Splitting and Single-Stream Decoding -/

/-- Family $\mathcal{O}_{\mathsf{A}}^k$ of $\bar{t}$-element profile subsets
$\Lambda \subseteq \mathcal{N}$ indexing the subpackets $W_{\Lambda,q}^k$ desired by a user $k \in
\mathcal{T}_{\mathsf{A}}$ assigned to profile $p = \mathsf{p}[k] \in \mathcal{N}$ during a
transmission triple of the first strategy. -/
def desiredSubpacketProfilesA (N : Finset ℕ) (tBar p : ℕ) : Finset (Finset ℕ) :=
  (Finset.powersetCard tBar N).filter (fun Λ ↦ p ∉ Λ)

/-- Definitional unfolding of `desiredSubpacketProfilesA`. -/
lemma desiredSubpacketProfilesA_def (N : Finset ℕ) (tBar p : ℕ) :
    desiredSubpacketProfilesA N tBar p =
      (Finset.powersetCard tBar N).filter (fun Λ ↦ p ∉ Λ) := rfl

/-- Membership characterization for `desiredSubpacketProfilesA`. -/
@[simp]
lemma mem_desiredSubpacketProfilesA {N : Finset ℕ} {tBar p : ℕ} {Λ : Finset ℕ} :
    Λ ∈ desiredSubpacketProfilesA N tBar p ↔ Λ ⊆ N ∧ Λ.card = tBar ∧ p ∉ Λ := by
  simp [desiredSubpacketProfilesA, Finset.mem_powersetCard, and_assoc]

/-- The desired subpacket profile subsets for profile $p \in \mathcal{N}$ coincide with the
$\bar{t}$-element subsets of $\mathcal{N} \setminus \{p\}$. -/
lemma desiredSubpacketProfilesA_eq_powersetCard_erase (N : Finset ℕ) (tBar p : ℕ) :
    desiredSubpacketProfilesA N tBar p = Finset.powersetCard tBar (N.erase p) := by
  ext Λ
  simp [desiredSubpacketProfilesA, Finset.mem_powersetCard, Finset.subset_erase, and_comm,
    and_assoc]

/-- For $|\mathcal{N}| = Q$, $p \in \mathcal{N}$, and $\bar{t} + 1 \le Q$, each served user receives
$\nu_2 = \binom{Q - 1}{Q - \bar{t} - 1}$ desired subpackets per transmission triple in the first
strategy ($|\mathcal{O}_{\mathsf{A}}^k| = \nu_2$). -/
theorem card_desiredSubpacketProfilesA {N : Finset ℕ} {tBar Q p : ℕ}
    (hN : N.card = Q) (hp : p ∈ N) (hQ : tBar + 1 ≤ Q) :
    (desiredSubpacketProfilesA N tBar p).card = nu2 Q tBar := by
  rw [desiredSubpacketProfilesA_eq_powersetCard_erase, Finset.card_powersetCard,
    Finset.card_erase_of_mem hp, hN, nu2_def]
  have hle : tBar ≤ Q - 1 := by omega
  rw [← Nat.choose_symm hle]
  congr 1
  omega

/-- Sub-transmission vector $\mathbf{x}_{\mathsf{A}}^j = \sum_{k \in \mathcal{T}_{\mathsf{A}}}
W_{\Lambda'(k)}^k \mathbf{w}_k^{\Lambda'(k)}$ in the SIC-free delivery scheme for the first
strategy, where $\Lambda'(k)$ selects the $j$-th desired subpacket profile subset from
$\mathcal{O}_{\mathsf{A}}^k$ for each user $k \in \mathcal{T}_{\mathsf{A}}$. -/
noncomputable def transmissionVectorASicFree {L : ℕ} {User : Type*}
    (T : Finset User) (Λchoice : User → Finset ℕ)
    (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L)) (W : Finset ℕ → User → ℂ) :
    EuclideanSpace ℂ (Fin L) :=
  ∑ k ∈ T, W (Λchoice k) k • w (Λchoice k) k

/-- Definitional unfolding of `transmissionVectorASicFree`. -/
lemma transmissionVectorASicFree_def {L : ℕ} {User : Type*}
    (T : Finset User) (Λchoice : User → Finset ℕ)
    (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L)) (W : Finset ℕ → User → ℂ) :
    transmissionVectorASicFree T Λchoice w W =
      ∑ k ∈ T, W (Λchoice k) k • w (Λchoice k) k := rfl

/-- Additive decomposition $\sum_{j=1}^{\nu_2} \mathbf{x}_{\mathsf{A}}^j = \mathbf{x}_{\mathsf{A}}$:
when the sub-transmission index $j \in \{1, \dots, \nu_2\}$ bijects onto each served user's desired
subpacket profile family $\mathcal{O}_{\mathsf{A}}^k$, summing the $\nu_2$ SIC-free sub-transmission
vectors recovers the full Strategy A transmission vector. -/
theorem sum_transmissionVectorASicFree_eq_transmissionVectorA
    {L : ℕ} {User : Type*} [DecidableEq User]
    (N : Finset ℕ) (tBar Q : ℕ) (S : ℕ → ℕ → Finset User) (c : ℕ)
    (pOf : User → ℕ) (Λchoice : ℕ → User → Finset ℕ)
    (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L)) (W : Finset ℕ → User → ℂ)
    (hpOf : ∀ p ∈ N, ∀ k ∈ S p c, pOf k = p)
    (hbij : ∀ k ∈ servedUsersA N S c,
      Set.BijOn (fun j ↦ Λchoice j k)
        (Finset.Icc 1 (nu2 Q tBar) : Set ℕ)
        (desiredSubpacketProfilesA N tBar (pOf k) : Set (Finset ℕ))) :
    ∑ j ∈ Finset.Icc 1 (nu2 Q tBar),
        transmissionVectorASicFree (servedUsersA N S c) (Λchoice j) w W =
      transmissionVectorA N tBar S c w W := by
  simp only [transmissionVectorASicFree]
  rw [Finset.sum_comm]
  trans (∑ k ∈ servedUsersA N S c,
    ∑ Λ ∈ desiredSubpacketProfilesA N tBar (pOf k), W Λ k • w Λ k)
  · refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    have hb := hbij k hk
    refine Finset.sum_bij (fun j _ ↦ Λchoice j k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      exact hb.mapsTo hj
    · intro j₁ hj₁ j₂ hj₂ heq
      exact hb.injOn hj₁ hj₂ heq
    · intro Λ hΛ
      rcases hb.surjOn hΛ with ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
  · simp only [desiredSubpacketProfilesA, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp only [transmissionVectorA]
    refine Finset.sum_congr rfl (fun Λ _ ↦ ?_)
    have hfilter :
        (servedUsersA N S c).filter (fun k ↦ pOf k ∉ Λ) =
          (N \ Λ).biUnion (fun p ↦ S p c) := by
      ext k
      simp only [servedUsersA, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨p, hpN, hkS⟩, hnot⟩
        rw [hpOf p hpN k hkS] at hnot
        exact ⟨p, ⟨hpN, hnot⟩, hkS⟩
      · rintro ⟨p, ⟨hpN, hpΛ⟩, hkS⟩
        rw [hpOf p hpN k hkS]
        exact ⟨⟨p, hpN, hkS⟩, hpΛ⟩
    rw [← Finset.sum_filter, hfilter]

/-- SIC-free single-stream decoding theorem: in each sub-transmission $\mathsf{A}^j$, after a served
user $k_0 \in \mathcal{T}_{\mathsf{A}}$ subtracts all locally cached streams (those $k \in
\mathcal{T}_{\mathsf{A}}$ whose selected subpacket index $\Lambda'(k)$ contains $\mathsf{p}[k_0]$)
and zero-forcing nulls all remaining uncached co-scheduled streams ($\langle \mathbf{h}_{k_0},
\mathbf{w}_k^{\Lambda'(k)} \rangle = 0$ for $k \ne k_0$ with $\mathsf{p}[k_0] \notin \Lambda'(k)$),
the residual received signal consists of the single interference-free desired stream
$W_{\Lambda'(k_0)}^{k_0} \langle \mathbf{h}_{k_0}, \mathbf{w}_{k_0}^{\Lambda'(k_0)} \rangle + n$
requiring no successive interference cancellation. -/
theorem strategyA_sicFree_single_stream_decoding
    {L : ℕ} {User : Type*}
    (T : Finset User) (pOf : User → ℕ) (Λchoice : User → Finset ℕ)
    (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L)) (W : Finset ℕ → User → ℂ)
    (h : EuclideanSpace ℂ (Fin L)) (n : ℂ) {k₀ : User}
    (hk₀ : k₀ ∈ T) (huncached : pOf k₀ ∉ Λchoice k₀)
    (hzf : ∀ k ∈ T, k ≠ k₀ → pOf k₀ ∉ Λchoice k → inner ℂ h (w (Λchoice k) k) = 0) :
    misoReceivedSignal h (transmissionVectorASicFree T Λchoice w W) n -
        (∑ k ∈ T.filter (fun k ↦ pOf k₀ ∈ Λchoice k),
          W (Λchoice k) k * inner ℂ h (w (Λchoice k) k)) =
      W (Λchoice k₀) k₀ * inner ℂ h (w (Λchoice k₀) k₀) + n := by
  classical
  have hsub : T.filter (fun k ↦ pOf k₀ ∈ Λchoice k) ⊆ T :=
    Finset.filter_subset _ T
  have hdes : ({k₀} : Finset User) ⊆ T \ T.filter (fun k ↦ pOf k₀ ∈ Λchoice k) := by
    rw [Finset.singleton_subset_iff, Finset.mem_sdiff, Finset.mem_filter]
    exact ⟨hk₀, fun hmem ↦ huncached hmem.2⟩
  have hcancel :=
    misoReceivedSignal_cache_and_zf_cancel T
      (T.filter (fun k ↦ pOf k₀ ∈ Λchoice k)) {k₀} hsub hdes h
      (fun k ↦ w (Λchoice k) k) (fun k ↦ W (Λchoice k) k) n ?_
  · simpa [transmissionVectorASicFree] using hcancel
  · intro k hk
    rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton] at hk
    exact hzf k hk.1.1 hk.2 (fun hmem ↦ hk.1.2 ⟨hk.1.1, hmem⟩)

/-- Family $\tilde{\mathcal{O}}_{\mathsf{B}}^k$ of $\bar{t}$-element profile subsets
$\Lambda = S_{\mathrm{sec}} \setminus B$ ($B \in \mathcal{B}$) indexing the $\nu_1$ subpackets
received by a user $k \in \tilde{\mathcal{T}}_{\mathsf{B}}$ assigned to a secondary profile
$p \in S_{\mathrm{sec}}$ during a transmission quintuple of the second strategy. -/
def desiredSubpacketProfilesB (tBar Q : ℕ) (Ssec : Finset ℕ) (p : ℕ) : Finset (Finset ℕ) :=
  ((tupleFamilyB tBar Q Ssec).filter (fun B ↦ p ∈ B)).image (fun B ↦ Ssec \ B)

/-- Definitional unfolding of `desiredSubpacketProfilesB`. -/
lemma desiredSubpacketProfilesB_def (tBar Q : ℕ) (Ssec : Finset ℕ) (p : ℕ) :
    desiredSubpacketProfilesB tBar Q Ssec p =
      ((tupleFamilyB tBar Q Ssec).filter (fun B ↦ p ∈ B)).image (fun B ↦ Ssec \ B) := rfl

/-- For $Q \ge \bar{t} + 2$, $|S_{\mathrm{sec}}| = Q - 1$, and $p \in S_{\mathrm{sec}}$, the family
$\tilde{\mathcal{O}}_{\mathsf{B}}^k$ has exact cardinality
$\nu_1 = \binom{Q - 2}{Q - \bar{t} - 2}$. -/
theorem card_desiredSubpacketProfilesB {tBar Q p : ℕ} {Ssec : Finset ℕ}
    (hQ : tBar + 2 ≤ Q) (hcard : Ssec.card = Q - 1) (hp : p ∈ Ssec) :
    (desiredSubpacketProfilesB tBar Q Ssec p).card = nu1 Q tBar := by
  rw [desiredSubpacketProfilesB, Finset.card_image_of_injOn,
    card_tupleFamilyB_containing hQ hcard hp]
  intro B₁ hB₁ B₂ hB₂ hEq
  dsimp at hEq
  rw [Finset.mem_coe, Finset.mem_filter, tupleFamilyB, Finset.mem_powersetCard] at hB₁ hB₂
  rw [← Finset.sdiff_sdiff_eq_self hB₁.1.1, ← Finset.sdiff_sdiff_eq_self hB₂.1.1, hEq]

/-- Sub-transmission vector $\mathbf{x}_{\mathsf{B}}^j = \sum_{k \in
\tilde{\mathcal{T}}_{\mathsf{B}}} W_{\tilde{\Lambda}(k)}^k \mathbf{w}_k^{\tilde{\Lambda}(k)}$ in the
SIC-free delivery scheme for the second strategy. -/
noncomputable def transmissionVectorBSicFree {L : ℕ} {User : Type*}
    (Ttilde : Finset User) (Λchoice : User → Finset ℕ)
    (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L)) (W : Finset ℕ → User → ℂ) :
    EuclideanSpace ℂ (Fin L) :=
  ∑ k ∈ Ttilde, W (Λchoice k) k • w (Λchoice k) k

/-- Definitional unfolding of `transmissionVectorBSicFree`. -/
lemma transmissionVectorBSicFree_def {L : ℕ} {User : Type*}
    (Ttilde : Finset User) (Λchoice : User → Finset ℕ)
    (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L)) (W : Finset ℕ → User → ℂ) :
    transmissionVectorBSicFree Ttilde Λchoice w W =
      ∑ k ∈ Ttilde, W (Λchoice k) k • w (Λchoice k) k := rfl

/-- Verification of the SIC-free delivery decomposition on the $12$-user network from the first
strategy ($P = 3, \bar{t} = 1, Q = 3, \mathcal{N} = \{1, 2, 3\}$): the desired subpacket profile
families for users $1$ and $2$ (both in profile $1$) are $\mathcal{O}_{\mathsf{A}_\circ}^1 =
\mathcal{O}_{\mathsf{A}_\circ}^2 = \{\{2\}, \{3\}\}$ of size $\nu_2 = 2$, and the zero-forcing
interfering user sets for user $1$ are $\mathcal{G}_1^{\{2\}} = \{2, 3, 10, 11, 12\}$ and
$\mathcal{G}_1^{\{3\}} = \{2, 3, 6, 7, 8\}$. -/
theorem example3_sicFree_verification :
    desiredSubpacketProfilesA {1, 2, 3} 1 1 = {{2}, {3}} ∧
      (desiredSubpacketProfilesA {1, 2, 3} 1 1).card = 2 ∧
      nu2 3 1 = 2 ∧
      interferingUsersA {1, 2, 3} {2} example1WindowS 1 1 = {2, 3, 10, 11, 12} ∧
      interferingUsersA {1, 2, 3} {3} example1WindowS 1 1 = {2, 3, 6, 7, 8} := by
  decide

/-! ### Canonical Sorted Remaining Profiles and Strategy B Activity Indicator -/

/-- Order relation sorting profile indices in non-increasing order of CC length $\delta_p$,
breaking ties by ascending profile index. -/
def descLenRel (δ : ℕ → ℕ) (a b : ℕ) : Prop :=
  δ b < δ a ∨ (δ a = δ b ∧ a ≤ b)

/-- Definitional unfolding of `descLenRel`. -/
lemma descLenRel_def (δ : ℕ → ℕ) (a b : ℕ) :
    descLenRel δ a b ↔ δ b < δ a ∨ (δ a = δ b ∧ a ≤ b) := Iff.rfl

/-- Decidability of `descLenRel`. -/
@[instance_reducible]
def descLenRel_decidable (δ : ℕ → ℕ) : DecidableRel (descLenRel δ) :=
  fun a b ↦ inferInstanceAs (Decidable (δ b < δ a ∨ (δ a = δ b ∧ a ≤ b)))

/-- Transitivity of `descLenRel`. -/
lemma descLenRel_isTrans (δ : ℕ → ℕ) : IsTrans ℕ (descLenRel δ) where
  trans _ _ _ h1 h2 := by
    rw [descLenRel_def] at h1 h2 ⊢
    omega

/-- Antisymmetry of `descLenRel`. -/
lemma descLenRel_antisymm (δ : ℕ → ℕ) : Std.Antisymm (descLenRel δ) where
  antisymm _ _ h1 h2 := by
    rw [descLenRel_def] at h1 h2
    omega

/-- Totality of `descLenRel`. -/
lemma descLenRel_total (δ : ℕ → ℕ) : Std.Total (descLenRel δ) where
  total a b := by
    rw [descLenRel_def, descLenRel_def]
    omega

/-- Canonical sorted list $\overline{\mathcal{P}}_r$ of profiles in $[P] \setminus \{r\}$
ordered in non-increasing order of CC profile length $\delta_p = \min(\hat{\eta}, \eta_p)$. -/
def remainingProfilesList (P ηHat : ℕ) (η : ℕ → ℕ) (r : ℕ) : List ℕ :=
  @Finset.sort ℕ ((Finset.Icc 1 P).erase r) (descLenRel (ccProfileLength ηHat η))
    (descLenRel_decidable (ccProfileLength ηHat η))
    (descLenRel_isTrans (ccProfileLength ηHat η))
    (descLenRel_antisymm (ccProfileLength ηHat η))
    (descLenRel_total (ccProfileLength ηHat η))

/-- The $c$-th element $\overline{\mathcal{P}}_r(c)$ ($1 \le c \le P - 1$) of the descending-sorted
remaining-profile list $\overline{\mathcal{P}}_r$. -/
def remainingProfilesSorted (P ηHat : ℕ) (η : ℕ → ℕ) (r c : ℕ) : ℕ :=
  (remainingProfilesList P ηHat η r)[c - 1]?.getD 0

/-- Definitional unfolding of `remainingProfilesSorted`. -/
lemma remainingProfilesSorted_def (P ηHat : ℕ) (η : ℕ → ℕ) (r c : ℕ) :
    remainingProfilesSorted P ηHat η r c =
      (remainingProfilesList P ηHat η r)[c - 1]?.getD 0 := rfl

/-- Length of `remainingProfilesList P ηHat η r` equals $P - 1$ when $r \in [P]$. -/
lemma length_remainingProfilesList {P ηHat : ℕ} {η : ℕ → ℕ} {r : ℕ}
    (hr : r ∈ Finset.Icc 1 P) :
    (remainingProfilesList P ηHat η r).length = P - 1 := by
  let := descLenRel_decidable (ccProfileLength ηHat η)
  let := descLenRel_isTrans (ccProfileLength ηHat η)
  let := descLenRel_antisymm (ccProfileLength ηHat η)
  let := descLenRel_total (ccProfileLength ηHat η)
  simp only [remainingProfilesList, Finset.length_sort, Finset.card_erase_of_mem hr,
    Nat.card_Icc, Nat.add_sub_cancel]

/-- For $r \in [P]$ and $c \in \{1, \dots, P - 1\}$, $\overline{\mathcal{P}}_r(c)$ belongs to
$[P] \setminus \{r\}$. -/
lemma remainingProfilesSorted_mem {P ηHat : ℕ} {η : ℕ → ℕ} {r c : ℕ}
    (hr : r ∈ Finset.Icc 1 P) (hc : c ∈ Finset.Icc 1 (P - 1)) :
    remainingProfilesSorted P ηHat η r c ∈ (Finset.Icc 1 P).erase r := by
  let := descLenRel_decidable (ccProfileLength ηHat η)
  let := descLenRel_isTrans (ccProfileLength ηHat η)
  let := descLenRel_antisymm (ccProfileLength ηHat η)
  let := descLenRel_total (ccProfileLength ηHat η)
  have hc_bounds := Finset.mem_Icc.mp hc
  have hlt : c - 1 < (remainingProfilesList P ηHat η r).length := by
    rw [length_remainingProfilesList hr]
    omega
  have hget :
      remainingProfilesSorted P ηHat η r c = (remainingProfilesList P ηHat η r)[c - 1] := by
    simp [remainingProfilesSorted_def, List.getElem?_eq_getElem hlt]
  rw [hget]
  exact (Finset.mem_sort _).mp (List.getElem_mem hlt)

/-- The canonical enumeration $c \mapsto \overline{\mathcal{P}}_r(c)$ is injective on
$\{1, \dots, P - 1\}$ when $r \in [P]$. -/
lemma remainingProfilesSorted_injOn {P ηHat : ℕ} {η : ℕ → ℕ} {r : ℕ}
    (hr : r ∈ Finset.Icc 1 P) :
    Set.InjOn (remainingProfilesSorted P ηHat η r) (Finset.Icc 1 (P - 1) : Set ℕ) := by
  let := descLenRel_decidable (ccProfileLength ηHat η)
  let := descLenRel_isTrans (ccProfileLength ηHat η)
  let := descLenRel_antisymm (ccProfileLength ηHat η)
  let := descLenRel_total (ccProfileLength ηHat η)
  intro c₁ hc₁ c₂ hc₂ heq
  rw [Finset.mem_coe, Finset.mem_Icc] at hc₁ hc₂
  have hlen : (remainingProfilesList P ηHat η r).length = P - 1 :=
    length_remainingProfilesList hr
  have h1 : c₁ - 1 < (remainingProfilesList P ηHat η r).length := by omega
  have h2 : c₂ - 1 < (remainingProfilesList P ηHat η r).length := by omega
  have hget :
      (remainingProfilesList P ηHat η r)[c₁ - 1] =
        (remainingProfilesList P ηHat η r)[c₂ - 1] := by
    simpa only [remainingProfilesSorted_def, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some] using heq
  have hnodup : (remainingProfilesList P ηHat η r).Nodup :=
    Finset.sort_nodup _ _
  have hidx : c₁ - 1 = c₂ - 1 := (List.Nodup.getElem_inj_iff hnodup).mp hget
  omega

/-- The canonical enumeration $\overline{\mathcal{P}}_r$ is sorted in non-increasing order of CC
profile length: if $1 \le c_1 \le c_2 \le P - 1$, then
$\delta_{\overline{\mathcal{P}}_r(c_2)} \le \delta_{\overline{\mathcal{P}}_r(c_1)}$. -/
lemma remainingProfilesSorted_antitone {P ηHat : ℕ} {η : ℕ → ℕ} {r c₁ c₂ : ℕ}
    (hr : r ∈ Finset.Icc 1 P) (hc₁ : 1 ≤ c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂ : c₂ ≤ P - 1) :
    ccProfileLength ηHat η (remainingProfilesSorted P ηHat η r c₂) ≤
      ccProfileLength ηHat η (remainingProfilesSorted P ηHat η r c₁) := by
  let := descLenRel_decidable (ccProfileLength ηHat η)
  let := descLenRel_isTrans (ccProfileLength ηHat η)
  let := descLenRel_antisymm (ccProfileLength ηHat η)
  let := descLenRel_total (ccProfileLength ηHat η)
  rcases eq_or_lt_of_le hc₁₂ with rfl | hlt_c
  · exact le_rfl
  · have hlen : (remainingProfilesList P ηHat η r).length = P - 1 :=
      length_remainingProfilesList hr
    have h1 : c₁ - 1 < (remainingProfilesList P ηHat η r).length := by omega
    have h2 : c₂ - 1 < (remainingProfilesList P ηHat η r).length := by omega
    have hpair : List.Pairwise (descLenRel (ccProfileLength ηHat η))
        (remainingProfilesList P ηHat η r) := Finset.pairwise_sort _ _
    have hrel := List.pairwise_iff_getElem.mp hpair (c₁ - 1) (c₂ - 1) h1 h2 (by omega)
    rw [descLenRel_def] at hrel
    simp only [remainingProfilesSorted_def, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some]
    omega

/-- Real-user window index set $\{i \in \mathrm{windowIndicesE}(\hat{\eta}, \theta, m) : i \le
\delta_r\}$ supporting the canonical activity indicator $I^+(\bar{\delta}_c, \mathcal{E}_r^m)$. -/
def strategyBRealIndices (ηHat θ δr m : ℕ) : Finset ℕ :=
  (windowIndicesE ηHat θ m).filter (· ≤ δr)

/-- Definitional unfolding of `strategyBRealIndices`. -/
lemma strategyBRealIndices_def (ηHat θ δr m : ℕ) :
    strategyBRealIndices ηHat θ δr m = (windowIndicesE ηHat θ m).filter (· ≤ δr) := rfl

/-- Canonical activity indicator $I^+(\bar{\delta}_c, \mathcal{E}_r^m)$ for the second
transmission strategy evaluated directly from `remainingProfilesSorted` and `indicatorIPlus`. -/
def strategyBIPlus (P α ηHat : ℕ) (η : ℕ → ℕ) (r c m _s : ℕ) : ℕ :=
  indicatorIPlus (ccProfileLength ηHat η (remainingProfilesSorted P ηHat η r c))
    (strategyBRealIndices ηHat (thetaB α ηHat) (ccProfileLength ηHat η r) m)

/-- Definitional unfolding of `strategyBIPlus`. -/
lemma strategyBIPlus_def (P α ηHat : ℕ) (η : ℕ → ℕ) (r c m s : ℕ) :
    strategyBIPlus P α ηHat η r c m s =
      indicatorIPlus (ccProfileLength ηHat η (remainingProfilesSorted P ηHat η r c))
        (strategyBRealIndices ηHat (thetaB α ηHat) (ccProfileLength ηHat η r) m) := rfl

/-- Equivalence between `strategyBIPlus` and `indicatorIPlus` evaluated on the concrete user set
`realUsersE`. -/
lemma strategyBIPlus_eq_indicatorIPlus_realUsersE {User : Type*} [DecidableEq User]
    (v : ℕ → User) (P α ηHat : ℕ) (η : ℕ → ℕ) (r c m s : ℕ) :
    indicatorIPlus (ccProfileLength ηHat η (remainingProfilesSorted P ηHat η r c))
        (realUsersE v (ccProfileLength ηHat η r) ηHat (thetaB α ηHat) m) =
      strategyBIPlus P α ηHat η r c m s := by
  simp only [strategyBIPlus, indicatorIPlus, realUsersE, strategyBRealIndices,
    Finset.card_eq_zero, Finset.image_eq_empty]

/-- When all caching profiles are non-empty ($\eta_p > 0$ for $p \in [P]$) and $\hat{\eta} > 0$, the
canonical Strategy B activity indicator equals $1$ on the valid quintuple index domain. -/
lemma strategyBIPlus_eq_one_of_pos {P α ηHat : ℕ} {η : ℕ → ℕ} {r c m : ℕ} (s : ℕ)
    (hr : r ∈ Finset.Icc 1 P) (hc : c ∈ Finset.Icc 1 (P - 1))
    (hηHat : 0 < ηHat) (hη_pos : ∀ p ∈ Finset.Icc 1 P, 0 < η p) :
    strategyBIPlus P α ηHat η r c m s = 1 := by
  rw [strategyBIPlus]
  refine indicatorIPlus_eq_one_of_pos ?_ _
  have hmem : remainingProfilesSorted P ηHat η r c ∈ Finset.Icc 1 P :=
    (Finset.erase_subset r (Finset.Icc 1 P)) (remainingProfilesSorted_mem hr hc)
  exact lt_min hηHat (hη_pos _ hmem)

end Papers.arxiv_2310_13298

end
