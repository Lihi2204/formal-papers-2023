module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Abolpour, MohammadJavad Salehi, Antti
   Tölli, "Cache-Aided Communications in MISO Networks with Dynamic User Behavior: A Universal
   Solution", arXiv:2304.11623 (v1), https://arxiv.org/abs/2304.11623. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11623.Basic

/-!
# Strategy A Elevation and Zero-Forcing Transmission

Formalization of the Strategy A coded caching (CC) elevation process, cyclic user blocks,
padded time slots, profile groups, zero-forcing (ZF) interference cancellation, and desired
subpacket recovery from `arXiv:2304.11623v1`, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_11623.phiA`, `strategyABlock`, `strategyASlot'`, `strategyASlot`:
  elevation block counts, cyclic `β`-window user blocks, and padded slots.
- `Papers.arxiv_2304_11623.strategyATailProfiles`, `strategyAProfileGroup`,
  `strategyAServedUsers`, `strategyAD`: tail profile subsets, profile groups, served user sets,
  and active slot counts.
- `Papers.arxiv_2304_11623.strategyAInterferenceSet`, `strategyASignal`, `strategyACachedSum`,
  `card_strategyAInterferenceSet_le`, `strategyA_received_signal_eq`,
  `card_strategyA_desired_subpackets`: ZF signal construction and interference-free decoding of
  `(Q - 1).choose (Q - t - 1)` desired subpackets.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.11623v1`):
- Strategy A elevation and transmission vector (Section `\label{subsection: Strategy A}`):
  `phiA`, `strategyABlock`, `strategyASlot`, `strategyATailProfiles`, `strategyAProfileGroup`,
  `strategyAServedUsers`, `strategyAInterferenceSet`, `strategyASignal`, `strategyACachedSum`,
  `strategyA_received_signal_eq`.
-/

namespace Papers.arxiv_2304_11623

public section

section StrategyABlocks

/-- Elevation block count for profile `p`: `φ_p = max β δ_p`. -/
def phiA {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P) : ℕ :=
  max beta (delta etaHat eta p)

theorem phiA_def {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) :
    phiA beta etaHat eta = fun p ↦ max beta (delta etaHat eta p) := by rfl

@[simp]
theorem phiA_apply {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P) :
    phiA beta etaHat eta p = max beta (delta etaHat eta p) := by rfl

/-- Lower bound `β ≤ φ_p`. -/
theorem beta_le_phiA {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P) :
    beta ≤ phiA beta etaHat eta p := by
  rw [phiA_apply]
  exact le_max_left _ _

/-- Lower bound `δ_p ≤ φ_p`. -/
theorem delta_le_phiA {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P) :
    delta etaHat eta p ≤ phiA beta etaHat eta p := by
  rw [phiA_apply]
  exact le_max_right _ _

/-- Upper bound `φ_p ≤ η̂` whenever `β ≤ η̂`. -/
theorem phiA_le_etaHat {P : ℕ} {beta etaHat : ℕ} (hbeta : beta ≤ etaHat)
    (eta : Fin P → ℕ) (p : Fin P) :
    phiA beta etaHat eta p ≤ etaHat := by
  rw [phiA_apply]
  exact max_le hbeta (delta_le_etaHat etaHat eta p)

/-- Antitonicity of `φ_p` whenever profile sizes `η` are antitone. -/
theorem antitone_phiA {P : ℕ} (beta etaHat : ℕ) {eta : Fin P → ℕ} (h : Antitone eta) :
    Antitone (phiA beta etaHat eta) :=
  fun _ _ hab ↦ by
    simp only [phiA_apply]
    exact max_le_max_left beta (antitone_delta etaHat h hab)

private theorem ccUser_mk_eq_of_mem {P : ℕ} {etaHat : ℕ} {eta : Fin P → ℕ} {p : Fin P}
    {u : User eta} (hp : u.1 = p) (hi : u.2.1 < delta etaHat eta p) :
    ccUser etaHat eta p ⟨u.2.1, hi⟩ = u := by
  cases u with
  | mk p' j =>
    simp only at hp hi
    subst hp
    refine Sigma.ext (ccUser_fst _ _ _ _) ?_
    exact (Fin.heq_ext_iff (congrArg eta (ccUser_fst _ _ _ _))).mpr
      (ccUser_snd_val etaHat eta p' ⟨j.1, hi⟩)

/-- Elevated user block `R_{p,j}` for profile `p` and block index
`j : Fin (phiA beta etaHat eta p)`: equals `ccProfileUsers etaHat eta p` when `δ_p ≤ β`, and
a cyclic `β`-window inside `ccProfileUsers etaHat eta p` when `δ_p > β`. -/
def strategyABlock {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P)
    (j : Fin (phiA beta etaHat eta p)) : Finset (User eta) :=
  if h : delta etaHat eta p ≤ beta then
    ccProfileUsers etaHat eta p
  else
    have hpos : 0 < delta etaHat eta p := by omega
    (Finset.univ : Finset (Fin beta)).image
      (fun i ↦ ccUser etaHat eta p ⟨(i.1 + j.1) % delta etaHat eta p, Nat.mod_lt _ hpos⟩)

theorem strategyABlock_def {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P)
    (j : Fin (phiA beta etaHat eta p)) :
    strategyABlock beta etaHat eta p j =
      if h : delta etaHat eta p ≤ beta then
        ccProfileUsers etaHat eta p
      else
        have hpos : 0 < delta etaHat eta p := by omega
        (Finset.univ : Finset (Fin beta)).image
          (fun i ↦ ccUser etaHat eta p ⟨(i.1 + j.1) % delta etaHat eta p,
            Nat.mod_lt _ hpos⟩) := by
  rfl

/-- Characterization of `strategyABlock` when `δ_p ≤ β`. -/
theorem strategyABlock_of_le {P : ℕ} {beta etaHat : ℕ} {eta : Fin P → ℕ} {p : Fin P}
    (h : delta etaHat eta p ≤ beta) (j : Fin (phiA beta etaHat eta p)) :
    strategyABlock beta etaHat eta p j = ccProfileUsers etaHat eta p := by
  rw [strategyABlock_def, dite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

/-- Characterization of `strategyABlock` when `β < δ_p`. -/
theorem strategyABlock_of_lt {P : ℕ} {beta etaHat : ℕ} {eta : Fin P → ℕ} {p : Fin P}
    (h : beta < delta etaHat eta p) (j : Fin (phiA beta etaHat eta p)) :
    strategyABlock beta etaHat eta p j =
      (Finset.univ : Finset (Fin beta)).image
        (fun i ↦ ccUser etaHat eta p ⟨(i.1 + j.1) % delta etaHat eta p,
          Nat.mod_lt _ (by omega)⟩) := by
  rw [strategyABlock_def]
  split_ifs with hle
  · exact absurd h (not_lt_of_ge hle)
  · rfl

/-- Every block `R_{p,j}` is a subset of the CC users of profile `p`. -/
theorem strategyABlock_subset_ccProfileUsers {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ)
    (p : Fin P) (j : Fin (phiA beta etaHat eta p)) :
    strategyABlock beta etaHat eta p j ⊆ ccProfileUsers etaHat eta p := by
  by_cases h : delta etaHat eta p ≤ beta
  · rw [strategyABlock_of_le h]
  · rw [strategyABlock_of_lt (lt_of_not_ge h)]
    intro u hu
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨i, rfl⟩
    rw [ccProfileUsers_def, Finset.mem_image]
    exact ⟨_, Finset.mem_univ _, rfl⟩

/-- Exact cardinality of `R_{p,j}` is `min β δ_p`. -/
theorem card_strategyABlock_eq_min {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ)
    (p : Fin P) (j : Fin (phiA beta etaHat eta p)) :
    (strategyABlock beta etaHat eta p j).card = min beta (delta etaHat eta p) := by
  by_cases h : delta etaHat eta p ≤ beta
  · rw [strategyABlock_of_le h, card_ccProfileUsers, min_eq_right h]
  · have hlt : beta < delta etaHat eta p := lt_of_not_ge h
    rw [strategyABlock_of_lt hlt, Finset.card_image_of_injective, Finset.card_fin,
      min_eq_left (le_of_lt hlt)]
    intro i₁ i₂ heq
    have hmod : (i₁.1 + j.1) % delta etaHat eta p = (i₂.1 + j.1) % delta etaHat eta p := by
      have h1 := congrArg Fin.val (ccUser_injective etaHat eta p heq)
      simpa using h1
    set d := delta etaHat eta p
    have hq : j.1 < d := by
      calc j.1 < phiA beta etaHat eta p := j.2
        _ = d := by rw [phiA_apply, max_eq_right (le_of_lt hlt)]
    have hi₁ : i₁.1 < d := lt_trans i₁.2 hlt
    have hi₂ : i₂.1 < d := lt_trans i₂.2 hlt
    ext
    by_cases c₁ : i₁.1 + j.1 < d <;> by_cases c₂ : i₂.1 + j.1 < d
    · rw [Nat.mod_eq_of_lt c₁, Nat.mod_eq_of_lt c₂] at hmod
      omega
    · have hc₂ : d ≤ i₂.1 + j.1 := le_of_not_gt c₂
      have hm₂ : (i₂.1 + j.1) % d = i₂.1 + j.1 - d := by
        have hlt2 : i₂.1 + j.1 - d < d := by omega
        rw [Nat.mod_eq_sub_mod hc₂, Nat.mod_eq_of_lt hlt2]
      rw [Nat.mod_eq_of_lt c₁, hm₂] at hmod
      omega
    · have hc₁ : d ≤ i₁.1 + j.1 := le_of_not_gt c₁
      have hm₁ : (i₁.1 + j.1) % d = i₁.1 + j.1 - d := by
        have hlt1 : i₁.1 + j.1 - d < d := by omega
        rw [Nat.mod_eq_sub_mod hc₁, Nat.mod_eq_of_lt hlt1]
      rw [hm₁, Nat.mod_eq_of_lt c₂] at hmod
      omega
    · have hc₁ : d ≤ i₁.1 + j.1 := le_of_not_gt c₁
      have hc₂ : d ≤ i₂.1 + j.1 := le_of_not_gt c₂
      have hm₁ : (i₁.1 + j.1) % d = i₁.1 + j.1 - d := by
        have hlt1 : i₁.1 + j.1 - d < d := by omega
        rw [Nat.mod_eq_sub_mod hc₁, Nat.mod_eq_of_lt hlt1]
      have hm₂ : (i₂.1 + j.1) % d = i₂.1 + j.1 - d := by
        have hlt2 : i₂.1 + j.1 - d < d := by omega
        rw [Nat.mod_eq_sub_mod hc₂, Nat.mod_eq_of_lt hlt2]
      rw [hm₁, hm₂] at hmod
      omega

/-- Cardinality bound `(strategyABlock beta etaHat eta p j).card ≤ β`. -/
theorem card_strategyABlock_le {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ)
    (p : Fin P) (j : Fin (phiA beta etaHat eta p)) :
    (strategyABlock beta etaHat eta p j).card ≤ beta := by
  rw [card_strategyABlock_eq_min]
  exact min_le_left _ _

/-- Every CC user `u` of profile `p` appears in exact `β` blocks `R_{p,j}` as `j` ranges over
`Fin (phiA beta etaHat eta p)`. -/
theorem strategyABlock_user_count {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P)
    {u : User eta} (hu : u ∈ ccProfileUsers etaHat eta p) :
    (Finset.univ.filter (fun j : Fin (phiA beta etaHat eta p) ↦
      u ∈ strategyABlock beta etaHat eta p j)).card = beta := by
  by_cases h : delta etaHat eta p ≤ beta
  · have hphi : phiA beta etaHat eta p = beta := by
      rw [phiA_apply, max_eq_left h]
    have hfilt :
        Finset.univ.filter (fun j : Fin (phiA beta etaHat eta p) ↦
          u ∈ strategyABlock beta etaHat eta p j) = Finset.univ := by
      ext j
      simp [strategyABlock_of_le h, hu]
    rw [hfilt, Finset.card_univ, Fintype.card_fin, hphi]
  · have hlt : beta < delta etaHat eta p := lt_of_not_ge h
    set d := delta etaHat eta p
    have hphi : phiA beta etaHat eta p = d := by
      rw [phiA_apply, max_eq_right (le_of_lt hlt)]
    rcases (mem_ccProfileUsers_iff etaHat eta p u).mp hu with ⟨hp, hud⟩
    let f : Fin beta → Fin (phiA beta etaHat eta p) := fun i ↦
      ⟨(u.2.1 + d - i.1) % d, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (delta_le_phiA _ _ _ _)⟩
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      have hmod : (u.2.1 + d - i₁.1) % d = (u.2.1 + d - i₂.1) % d := congrArg Fin.val heq
      have hi₁ : i₁.1 < d := lt_trans i₁.2 hlt
      have hi₂ : i₂.1 < d := lt_trans i₂.2 hlt
      have hval : ∀ x : ℕ, x < d →
          (u.2.1 + d - x) % d = if x ≤ u.2.1 then u.2.1 - x else u.2.1 + d - x := by
        intro x hx
        split_ifs with hxu
        · have hsub : u.2.1 + d - x = (u.2.1 - x) + d := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hval i₁.1 hi₁, hval i₂.1 hi₂] at hmod
      ext
      split_ifs at hmod with h1 h2 <;> omega
    have himg :
        Finset.univ.filter (fun j : Fin (phiA beta etaHat eta p) ↦
          u ∈ strategyABlock beta etaHat eta p j) = Finset.univ.image f := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        strategyABlock_of_lt hlt]
      constructor
      · rintro ⟨i, hi_eq⟩
        have hmod : (i.1 + j.1) % d = u.2.1 := by
          have hval := congrArg (fun v : User eta ↦ v.2.1) hi_eq
          rw [ccUser_snd_val] at hval
          exact hval
        have hj : j.1 < d := by
          calc j.1 < phiA beta etaHat eta p := j.2
            _ = d := hphi
        have hi : i.1 < d := lt_trans i.2 hlt
        refine ⟨i, ?_⟩
        ext
        simp only [f]
        by_cases hsum : i.1 + j.1 < d
        · rw [Nat.mod_eq_of_lt hsum] at hmod
          have hsub : u.2.1 + d - i.1 = j.1 + d := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have hle : d ≤ i.1 + j.1 := le_of_not_gt hsum
          have hm : (i.1 + j.1) % d = i.1 + j.1 - d := by
            rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
          rw [hm] at hmod
          have hsub : u.2.1 + d - i.1 = j.1 := by omega
          rw [hsub, Nat.mod_eq_of_lt hj]
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        have hi : i.1 < d := lt_trans i.2 hlt
        have hmod : (i.1 + (u.2.1 + d - i.1) % d) % d = u.2.1 := by
          by_cases hiu : i.1 ≤ u.2.1
          · have hsub : u.2.1 + d - i.1 = (u.2.1 - i.1) + d := by omega
            have hmod1 : (u.2.1 - i.1) % d = u.2.1 - i.1 := Nat.mod_eq_of_lt (by omega)
            rw [hsub, Nat.add_mod_right, hmod1]
            have hadd : i.1 + (u.2.1 - i.1) = u.2.1 := by omega
            rw [hadd, Nat.mod_eq_of_lt hud]
          · have hmod1 : (u.2.1 + d - i.1) % d = u.2.1 + d - i.1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod1]
            have hadd : i.1 + (u.2.1 + d - i.1) = u.2.1 + d := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hud]
        have hfin : (⟨(i.1 + (f i).1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) =
            ⟨u.2.1, hud⟩ := by
          ext
          exact hmod
        rw [hfin]
        exact ccUser_mk_eq_of_mem hp hud
    rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- Padded Strategy A slot `S'_{p,c}` indexed by `c : ℕ`: equals `R_{p,c}` when `c < φ_p`, and
`∅` when `c ≥ φ_p`. -/
def strategyASlot' {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P) (c : ℕ) :
    Finset (User eta) :=
  if h : c < phiA beta etaHat eta p then strategyABlock beta etaHat eta p ⟨c, h⟩ else ∅

theorem strategyASlot'_def {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P) (c : ℕ) :
    strategyASlot' beta etaHat eta p c =
      if h : c < phiA beta etaHat eta p then
        strategyABlock beta etaHat eta p ⟨c, h⟩
      else ∅ := by rfl

/-- Strategy A slot `S_{p,j}` indexed by `j : Fin etaHat`. -/
def strategyASlot {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P) (j : Fin etaHat) :
    Finset (User eta) :=
  strategyASlot' beta etaHat eta p j.1

theorem strategyASlot_def {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P)
    (j : Fin etaHat) :
    strategyASlot beta etaHat eta p j = strategyASlot' beta etaHat eta p j.1 := by rfl

@[simp]
theorem strategyASlot_apply {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P)
    (j : Fin etaHat) :
    strategyASlot beta etaHat eta p j = strategyASlot' beta etaHat eta p j.1 := by rfl

theorem strategyASlot'_eq_strategyABlock {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P)
    {c : ℕ} (hc : c < phiA beta etaHat eta p) :
    strategyASlot' beta etaHat eta p c = strategyABlock beta etaHat eta p ⟨c, hc⟩ := by
  rw [strategyASlot'_def]
  split_ifs
  rfl

theorem strategyASlot'_eq_empty {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P)
    {c : ℕ} (hc : phiA beta etaHat eta p ≤ c) :
    strategyASlot' beta etaHat eta p c = ∅ := by
  rw [strategyASlot'_def]
  split_ifs with hlt
  · exact absurd hlt (not_lt_of_ge hc)
  · rfl

theorem strategyASlot'_subset_ccProfileUsers {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ)
    (p : Fin P) (c : ℕ) :
    strategyASlot' beta etaHat eta p c ⊆ ccProfileUsers etaHat eta p := by
  by_cases hc : c < phiA beta etaHat eta p
  · rw [strategyASlot'_eq_strategyABlock beta etaHat eta p hc]
    exact strategyABlock_subset_ccProfileUsers beta etaHat eta p ⟨c, hc⟩
  · rw [strategyASlot'_eq_empty beta etaHat eta p (le_of_not_gt hc)]
    exact Finset.empty_subset _

theorem strategyASlot'_fst_eq {P : ℕ} {beta etaHat : ℕ} {eta : Fin P → ℕ} {p : Fin P} {c : ℕ}
    {u : User eta} (hu : u ∈ strategyASlot' beta etaHat eta p c) :
    u.1 = p := by
  have hmem := strategyASlot'_subset_ccProfileUsers beta etaHat eta p c hu
  exact ((mem_ccProfileUsers_iff etaHat eta p u).mp hmem).1

theorem card_strategyASlot'_le {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P)
    (c : ℕ) :
    (strategyASlot' beta etaHat eta p c).card ≤ beta := by
  by_cases hc : c < phiA beta etaHat eta p
  · rw [strategyASlot'_eq_strategyABlock beta etaHat eta p hc]
    exact card_strategyABlock_le beta etaHat eta p ⟨c, hc⟩
  · rw [strategyASlot'_eq_empty beta etaHat eta p (le_of_not_gt hc), Finset.card_empty]
    exact Nat.zero_le beta

theorem card_strategyASlot_le {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P)
    (j : Fin etaHat) :
    (strategyASlot beta etaHat eta p j).card ≤ beta := by
  rw [strategyASlot_apply]
  exact card_strategyASlot'_le beta etaHat eta p j.1

/-- For any bound `M ≥ φ_p`, a CC user `u` of profile `p` appears in exact `β` slots among
`c : Fin M`. -/
theorem strategyASlot'_user_count {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P)
    {M : ℕ} (hM : phiA beta etaHat eta p ≤ M) {u : User eta}
    (hu : u ∈ ccProfileUsers etaHat eta p) :
    (Finset.univ.filter (fun c : Fin M ↦ u ∈ strategyASlot' beta etaHat eta p c.1)).card =
      beta := by
  let emb : Fin (phiA beta etaHat eta p) → Fin M := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hM⟩
  have hemb_inj : Function.Injective emb := by
    intro j₁ j₂ h
    ext
    exact congrArg (Fin.val : Fin M → ℕ) h
  have himg :
      Finset.univ.filter (fun c : Fin M ↦ u ∈ strategyASlot' beta etaHat eta p c.1) =
        (Finset.univ.filter (fun j : Fin (phiA beta etaHat eta p) ↦
          u ∈ strategyABlock beta etaHat eta p j)).image emb := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hc
      by_cases hlt : c.1 < phiA beta etaHat eta p
      · refine ⟨⟨c.1, hlt⟩, ?_, Fin.ext rfl⟩
        rwa [← strategyASlot'_eq_strategyABlock beta etaHat eta p hlt]
      · rw [strategyASlot'_eq_empty beta etaHat eta p (le_of_not_gt hlt)] at hc
        simp at hc
    · rintro ⟨j, hj, rfl⟩
      rwa [strategyASlot'_eq_strategyABlock beta etaHat eta p j.2]
  rw [himg, Finset.card_image_of_injective _ hemb_inj,
    strategyABlock_user_count beta etaHat eta p hu]

end StrategyABlocks

section StrategyATransmission

/-- Collection `M_r` of `(Q - 1)`-element subsets of `tailProfiles r`. -/
def strategyATailProfiles {P : ℕ} (Q : ℕ) (r : Fin P) : Finset (Finset (Fin P)) :=
  (tailProfiles r).powersetCard (Q - 1)

theorem strategyATailProfiles_def {P : ℕ} (Q : ℕ) (r : Fin P) :
    strategyATailProfiles Q r = (tailProfiles r).powersetCard (Q - 1) := by rfl

@[simp]
theorem mem_strategyATailProfiles_iff {P : ℕ} (Q : ℕ) (r : Fin P) (M : Finset (Fin P)) :
    M ∈ strategyATailProfiles Q r ↔ M ⊆ tailProfiles r ∧ M.card = Q - 1 := by
  simp [strategyATailProfiles_def]

theorem card_strategyATailProfiles {P : ℕ} (Q : ℕ) (r : Fin P) :
    (strategyATailProfiles Q r).card = (P - r.1 - 1).choose (Q - 1) := by
  rw [strategyATailProfiles_def, Finset.card_powersetCard, card_tailProfiles]

theorem r_notMem_of_mem_strategyATailProfiles {P : ℕ} {Q : ℕ} {r : Fin P} {M : Finset (Fin P)}
    (hM : M ∈ strategyATailProfiles Q r) : r ∉ M := by
  intro hr
  have hsub := ((mem_strategyATailProfiles_iff Q r M).mp hM).1
  exact (lt_irrefl r) ((mem_tailProfiles_iff r r).mp (hsub hr))

/-- Profile group `N_{r,M} = insert r M` served in a Strategy A transmission. -/
def strategyAProfileGroup {P : ℕ} (r : Fin P) (M : Finset (Fin P)) : Finset (Fin P) :=
  insert r M

theorem strategyAProfileGroup_def {P : ℕ} (r : Fin P) (M : Finset (Fin P)) :
    strategyAProfileGroup r M = insert r M := by rfl

@[simp]
theorem mem_strategyAProfileGroup_iff {P : ℕ} (r : Fin P) (M : Finset (Fin P)) (p : Fin P) :
    p ∈ strategyAProfileGroup r M ↔ p = r ∨ p ∈ M := by
  simp [strategyAProfileGroup_def]

theorem card_strategyAProfileGroup {P : ℕ} (Q : ℕ) (hQ : 1 ≤ Q) (r : Fin P)
    {M : Finset (Fin P)} (hM : M ∈ strategyATailProfiles Q r) :
    (strategyAProfileGroup r M).card = Q := by
  have hnot := r_notMem_of_mem_strategyATailProfiles hM
  have hcard := ((mem_strategyATailProfiles_iff Q r M).mp hM).2
  rw [strategyAProfileGroup_def, Finset.card_insert_of_notMem hnot, hcard]
  exact Nat.sub_add_cancel hQ

theorem le_of_mem_strategyAProfileGroup {P : ℕ} {Q : ℕ} {r : Fin P} {M : Finset (Fin P)}
    (hM : M ∈ strategyATailProfiles Q r) {p : Fin P} (hp : p ∈ strategyAProfileGroup r M) :
    r ≤ p := by
  rcases (mem_strategyAProfileGroup_iff r M p).mp hp with rfl | hpM
  · exact le_rfl
  · have hsub := ((mem_strategyATailProfiles_iff Q r M).mp hM).1
    exact le_of_lt ((mem_tailProfiles_iff r p).mp (hsub hpM))

/-- Set of served CC users `T_{r,c,M}` for profile `r`, slot index `c`, and tail group `M`. -/
def strategyAServedUsers {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (r : Fin P) (c : ℕ)
    (M : Finset (Fin P)) : Finset (User eta) :=
  (strategyAProfileGroup r M).biUnion (fun p ↦ strategyASlot' beta etaHat eta p c)

theorem strategyAServedUsers_def {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (r : Fin P) (c : ℕ)
    (M : Finset (Fin P)) :
    strategyAServedUsers beta etaHat eta r c M =
      (strategyAProfileGroup r M).biUnion (fun p ↦ strategyASlot' beta etaHat eta p c) := by
  rfl

@[simp]
theorem mem_strategyAServedUsers_iff {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (r : Fin P)
    (c : ℕ) (M : Finset (Fin P)) (u : User eta) :
    u ∈ strategyAServedUsers beta etaHat eta r c M ↔
      u.1 ∈ strategyAProfileGroup r M ∧ u ∈ strategyASlot' beta etaHat eta u.1 c := by
  simp only [strategyAServedUsers_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hu⟩
    have hup : u.1 = p := strategyASlot'_fst_eq hu
    subst hup
    exact ⟨hp, hu⟩
  · rintro ⟨hp, hu⟩
    exact ⟨u.1, hp, hu⟩

theorem strategyAServedUsers_subset_ccUserSet {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ)
    (r : Fin P) (c : ℕ) (M : Finset (Fin P)) :
    strategyAServedUsers beta etaHat eta r c M ⊆ ccUserSet etaHat eta := by
  intro u hu
  rw [mem_strategyAServedUsers_iff] at hu
  have hmem := strategyASlot'_subset_ccProfileUsers beta etaHat eta u.1 c hu.2
  rw [ccUserSet_def, Finset.mem_biUnion]
  exact ⟨u.1, Finset.mem_univ _, hmem⟩

theorem card_strategyAServedUsers_le {P : ℕ} (Q : ℕ) (hQ : 1 ≤ Q) (beta etaHat : ℕ)
    (eta : Fin P → ℕ) (r : Fin P) (c : ℕ) {M : Finset (Fin P)}
    (hM : M ∈ strategyATailProfiles Q r) :
    (strategyAServedUsers beta etaHat eta r c M).card ≤ Q * beta := by
  rw [strategyAServedUsers_def]
  calc ((strategyAProfileGroup r M).biUnion
          (fun p ↦ strategyASlot' beta etaHat eta p c)).card
      ≤ ∑ p ∈ strategyAProfileGroup r M, (strategyASlot' beta etaHat eta p c).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ strategyAProfileGroup r M, beta :=
        Finset.sum_le_sum fun p _ ↦ card_strategyASlot'_le beta etaHat eta p c
    _ = (strategyAProfileGroup r M).card * beta := by simp
    _ = Q * beta := by rw [card_strategyAProfileGroup Q hQ r hM]

/-- Link between slot-indexed `strategyASlot` and `strategyAServedUsers` when `β ≤ η̂` and
`c < φ_r`. -/
theorem strategyAServedUsers_eq_biUnion_strategyASlot {P : ℕ} {beta etaHat : ℕ}
    (hbeta : beta ≤ etaHat) (eta : Fin P → ℕ) (r : Fin P) {c : ℕ}
    (hc : c < phiA beta etaHat eta r) (M : Finset (Fin P)) :
    strategyAServedUsers beta etaHat eta r c M =
      (strategyAProfileGroup r M).biUnion
        (fun p ↦ strategyASlot beta etaHat eta p
          ⟨c, lt_of_lt_of_le hc (phiA_le_etaHat hbeta eta r)⟩) := by
  rfl

/-- Active slot count `D(δ_r)` for profile `r`: equals `0` if `δ_r = 0`, and `φ_r` otherwise. -/
def strategyAD {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (r : Fin P) : ℕ :=
  if delta etaHat eta r = 0 then 0 else phiA beta etaHat eta r

theorem strategyAD_def {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (r : Fin P) :
    strategyAD beta etaHat eta r =
      if delta etaHat eta r = 0 then 0 else phiA beta etaHat eta r := by rfl

@[simp]
theorem strategyAD_apply {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (r : Fin P) :
    strategyAD beta etaHat eta r =
      if delta etaHat eta r = 0 then 0 else phiA beta etaHat eta r := by rfl

/-- Interference set `G_{r,c,M,Λ}` of active users in profiles `(N_{r,M} \ Λ)`. -/
def strategyAInterferenceSet {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (r : Fin P) (c : ℕ)
    (M Λ : Finset (Fin P)) : Finset (User eta) :=
  ((strategyAProfileGroup r M) \ Λ).biUnion (fun p ↦ strategyASlot' beta etaHat eta p c)

theorem strategyAInterferenceSet_def {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ) (r : Fin P)
    (c : ℕ) (M Λ : Finset (Fin P)) :
    strategyAInterferenceSet beta etaHat eta r c M Λ =
      ((strategyAProfileGroup r M) \ Λ).biUnion
        (fun p ↦ strategyASlot' beta etaHat eta p c) := by
  rfl

@[simp]
theorem mem_strategyAInterferenceSet_iff {P : ℕ} (beta etaHat : ℕ) (eta : Fin P → ℕ)
    (r : Fin P) (c : ℕ) (M Λ : Finset (Fin P)) (u : User eta) :
    u ∈ strategyAInterferenceSet beta etaHat eta r c M Λ ↔
      u.1 ∈ (strategyAProfileGroup r M) \ Λ ∧ u ∈ strategyASlot' beta etaHat eta u.1 c := by
  simp only [strategyAInterferenceSet_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hu⟩
    have hup : u.1 = p := strategyASlot'_fst_eq hu
    subst hup
    exact ⟨hp, hu⟩
  · rintro ⟨hp, hu⟩
    exact ⟨u.1, hp, hu⟩

/-- Each active interference set has at most `(Q - t) * β` users, staying within spatial
multiplexing gain `α` whenever `(Q - t) * β ≤ α`. -/
theorem card_strategyAInterferenceSet_le {P : ℕ} (Q t : ℕ) (hQ : 1 ≤ Q) (beta etaHat : ℕ)
    (eta : Fin P → ℕ) (r : Fin P) (c : ℕ) {M Λ : Finset (Fin P)}
    (hM : M ∈ strategyATailProfiles Q r)
    (hΛ : Λ ∈ (strategyAProfileGroup r M).powersetCard t) :
    (strategyAInterferenceSet beta etaHat eta r c M Λ).card ≤ (Q - t) * beta := by
  rw [strategyAInterferenceSet_def]
  rw [Finset.mem_powersetCard] at hΛ
  have hdiff : ((strategyAProfileGroup r M) \ Λ).card = Q - t := by
    rw [Finset.card_sdiff_of_subset hΛ.1, card_strategyAProfileGroup Q hQ r hM, hΛ.2]
  calc (((strategyAProfileGroup r M) \ Λ).biUnion
          (fun p ↦ strategyASlot' beta etaHat eta p c)).card
      ≤ ∑ p ∈ (strategyAProfileGroup r M) \ Λ, (strategyASlot' beta etaHat eta p c).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ (strategyAProfileGroup r M) \ Λ, beta :=
        Finset.sum_le_sum fun p _ ↦ card_strategyASlot'_le beta etaHat eta p c
    _ = ((strategyAProfileGroup r M) \ Λ).card * beta := by simp
    _ = (Q - t) * beta := by rw [hdiff]

/-- Strategy A transmission vector `x_{r,c,M} ∈ EuclideanSpace ℂ (Fin L)` constructed from
zero-forcing precoders on each interference set `G_{r,c,M,Λ}`. -/
noncomputable def strategyASignal {P L : ℕ} (beta etaHat t : ℕ) (eta : Fin P → ℕ)
    (h : User eta → EuclideanSpace ℂ (Fin L)) (sym : User eta → Finset (Fin P) → ℂ)
    (r : Fin P) (c : ℕ) (M : Finset (Fin P)) : EuclideanSpace ℂ (Fin L) :=
  ∑ Λ ∈ (strategyAProfileGroup r M).powersetCard t,
    ∑ k ∈ strategyAInterferenceSet beta etaHat eta r c M Λ,
      sym k Λ • zfPrecoder h (strategyAInterferenceSet beta etaHat eta r c M Λ) k

theorem strategyASignal_def {P L : ℕ} (beta etaHat t : ℕ) (eta : Fin P → ℕ)
    (h : User eta → EuclideanSpace ℂ (Fin L)) (sym : User eta → Finset (Fin P) → ℂ)
    (r : Fin P) (c : ℕ) (M : Finset (Fin P)) :
    strategyASignal beta etaHat t eta h sym r c M =
      ∑ Λ ∈ (strategyAProfileGroup r M).powersetCard t,
        ∑ k ∈ strategyAInterferenceSet beta etaHat eta r c M Λ,
          sym k Λ • zfPrecoder h (strategyAInterferenceSet beta etaHat eta r c M Λ) k := by rfl

/-- Cached interference sum regenerated and subtracted by user `u` from its local cache
`cacheSet t u.1`. -/
noncomputable def strategyACachedSum {P L : ℕ} (beta etaHat t : ℕ) (eta : Fin P → ℕ)
    (h : User eta → EuclideanSpace ℂ (Fin L)) (sym : User eta → Finset (Fin P) → ℂ)
    (r : Fin P) (c : ℕ) (M : Finset (Fin P)) (u : User eta) : ℂ :=
  ∑ Λ ∈ (strategyAProfileGroup r M).powersetCard t with u.1 ∈ Λ,
    ∑ k ∈ strategyAInterferenceSet beta etaHat eta r c M Λ,
      sym k Λ * inner ℂ (h u)
        (zfPrecoder h (strategyAInterferenceSet beta etaHat eta r c M Λ) k)

theorem strategyACachedSum_def {P L : ℕ} (beta etaHat t : ℕ) (eta : Fin P → ℕ)
    (h : User eta → EuclideanSpace ℂ (Fin L)) (sym : User eta → Finset (Fin P) → ℂ)
    (r : Fin P) (c : ℕ) (M : Finset (Fin P)) (u : User eta) :
    strategyACachedSum beta etaHat t eta h sym r c M u =
      ∑ Λ ∈ (strategyAProfileGroup r M).powersetCard t with u.1 ∈ Λ,
        ∑ k ∈ strategyAInterferenceSet beta etaHat eta r c M Λ,
          sym k Λ * inner ℂ (h u)
            (zfPrecoder h (strategyAInterferenceSet beta etaHat eta r c M Λ) k) := by rfl

/-- Every mini-file index `Λ` appearing in `strategyACachedSum` lies in `cacheSet t u.1`. -/
theorem strategyACachedSum_mem_cacheSet {P : ℕ} {t : ℕ} {eta : Fin P → ℕ} {r : Fin P}
    {M Λ : Finset (Fin P)} {u : User eta}
    (hΛ : Λ ∈ ((strategyAProfileGroup r M).powersetCard t).filter (u.1 ∈ ·)) :
    Λ ∈ cacheSet t u.1 := by
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hΛ
  exact (mem_cacheSet_iff t u.1 Λ).mpr ⟨hΛ.1.2, hΛ.2⟩

/-- Zero-forcing decoding for Strategy A: assuming linear independence of channels on each
active interference set, any served user `u` recovers the clean superposition of its
`((N_{r,M}).erase u.1).powersetCard t` desired subpackets after cancelling cached terms. -/
theorem strategyA_received_signal_eq {P L : ℕ} (beta etaHat t : ℕ) (eta : Fin P → ℕ)
    (h : User eta → EuclideanSpace ℂ (Fin L)) (sym : User eta → Finset (Fin P) → ℂ)
    (r : Fin P) (c : ℕ) (M : Finset (Fin P)) (u : User eta)
    (hu_grp : u.1 ∈ strategyAProfileGroup r M)
    (hu_slot : u ∈ strategyASlot' beta etaHat eta u.1 c)
    (hlin : ∀ Λ ∈ (strategyAProfileGroup r M).powersetCard t,
      LinearIndepOn ℂ h (strategyAInterferenceSet beta etaHat eta r c M Λ : Set (User eta))) :
    inner ℂ (h u) (strategyASignal beta etaHat t eta h sym r c M) -
        strategyACachedSum beta etaHat t eta h sym r c M u =
      ∑ Λ ∈ ((strategyAProfileGroup r M).erase u.1).powersetCard t, sym u Λ := by
  rw [strategyASignal_def, strategyACachedSum_def, inner_sum]
  have hinner :
      (∑ Λ ∈ (strategyAProfileGroup r M).powersetCard t,
        inner ℂ (h u) (∑ k ∈ strategyAInterferenceSet beta etaHat eta r c M Λ,
          sym k Λ • zfPrecoder h (strategyAInterferenceSet beta etaHat eta r c M Λ) k)) =
      ∑ Λ ∈ (strategyAProfileGroup r M).powersetCard t,
        ∑ k ∈ strategyAInterferenceSet beta etaHat eta r c M Λ,
          sym k Λ * inner ℂ (h u)
            (zfPrecoder h (strategyAInterferenceSet beta etaHat eta r c M Λ) k) := by
    refine Finset.sum_congr rfl fun Λ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact inner_smul_right _ _ _
  rw [hinner, ← Finset.sum_filter_add_sum_filter_not
    ((strategyAProfileGroup r M).powersetCard t) (fun Λ ↦ u.1 ∈ Λ)]
  rw [add_sub_cancel_left]
  have hfilt :
      ((strategyAProfileGroup r M).powersetCard t).filter (fun Λ ↦ u.1 ∉ Λ) =
        ((strategyAProfileGroup r M).erase u.1).powersetCard t := by
    ext Λ
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
    tauto
  rw [hfilt]
  refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
  have hΛ_pow : Λ ∈ (strategyAProfileGroup r M).powersetCard t := by
    rw [Finset.mem_powersetCard] at hΛ ⊢
    exact ⟨Finset.Subset.trans hΛ.1 (Finset.erase_subset _ _), hΛ.2⟩
  have hu_notin : u.1 ∉ Λ := by
    rw [Finset.mem_powersetCard, Finset.subset_erase] at hΛ
    exact hΛ.1.2
  have hu_mem : u ∈ strategyAInterferenceSet beta etaHat eta r c M Λ :=
    (mem_strategyAInterferenceSet_iff beta etaHat eta r c M Λ u).mpr
      ⟨Finset.mem_sdiff.mpr ⟨hu_grp, hu_notin⟩, hu_slot⟩
  have hlinΛ := hlin Λ hΛ_pow
  rw [Finset.sum_eq_single u]
  · rw [inner_zfPrecoder_self hlinΛ hu_mem, mul_one]
  · intro k hk hne
    rw [inner_zfPrecoder_ne hlinΛ hk hu_mem hne.symm, mul_zero]
  · intro hnot
    exact False.elim (hnot hu_mem)

/-- Number of desired subpackets delivered to a served user `u` in one Strategy A transmission is
`(Q - 1).choose t = (Q - 1).choose (Q - t - 1)`. -/
theorem card_strategyA_desired_subpackets {P : ℕ} (Q t : ℕ) (htQ : t + 1 ≤ Q) (r : Fin P)
    {M : Finset (Fin P)} (hM : M ∈ strategyATailProfiles Q r) {p : Fin P}
    (hp : p ∈ strategyAProfileGroup r M) :
    (((strategyAProfileGroup r M).erase p).powersetCard t).card = (Q - 1).choose t ∧
      (Q - 1).choose t = (Q - 1).choose (Q - t - 1) := by
  have hQ : 1 ≤ Q := by omega
  have hcard1 :
      (((strategyAProfileGroup r M).erase p).powersetCard t).card = (Q - 1).choose t := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hp,
      card_strategyAProfileGroup Q hQ r hM]
  have hsymm : (Q - 1).choose t = (Q - 1).choose (Q - t - 1) := by
    have heq : Q - 1 - t = Q - t - 1 := by omega
    rw [← heq, Nat.choose_symm (by omega)]
  exact ⟨hcard1, hsymm⟩

end StrategyATransmission

end

end Papers.arxiv_2304_11623
