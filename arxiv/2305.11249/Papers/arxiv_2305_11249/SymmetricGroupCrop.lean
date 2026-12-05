module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernat Bassols-Cornudella, Francesco
   Viganò, "Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces",
   arXiv:2305.11249, https://arxiv.org/abs/2305.11249, DOI: https://doi.org/10.5802/alco.361.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11249.WeightedCayley
public import TauCeti.Combinatorics.Young.RimHook
public import TauCeti.Combinatorics.Young.StandardTableau.Skew
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import TauCeti.RepresentationTheory.Symmetric.Specht.SmallDegrees

/-!
# Symmetric Group Fixed-Point Weight and `Crop(μ, k)`

Formalization of the symmetric-group representation setup, `Crop(μ, k)`, its equivalence with
standard skew Young tableaux, its boundary/vanishing properties, and its single-box rim-hook
recurrence from Bernat Bassols-Cornudella and Francesco Viganò, *Binomial Cayley Graphs and
Applications to Dynamics on Finite Spaces* (`accepted_arxiv.tex`),
over Mathlib, `TauCeti`, and `Papers.«arxiv-2305.11249».WeightedCayley`.

The Kostka-number identification appears in `Papers.«arxiv-2305.11249».SymmetricGroupKostka`;
spectral formulas, subgroup reduction, longest increasing subsequences, and symmetric-group
witnesses appear in `Papers.«arxiv-2305.11249».SymmetricGroup`.

## Main declarations

- Fixed-point weight & representations: `fixedPointWeight`, `instIsNormalWeightFixedPointWeight`,
  `permRep`, `character_permRep`, `spechtModuleℂ_isIrreducible`,
  `pairwise_isEmpty_equiv_spechtModuleℂ`, `card_partition_eq_card_conjClasses`.
- `Crop(μ, k)` & tableaux equivalences: `RimHookOneChain`, `crop`, `crop_eq_zero_of_lt`,
  `rimHookOneChainEquivSkewSYT`, `crop_eq_card_skewStandardYoungTableau`, `crop_self`,
  `crop_self_eq_standardCount_and_spechtChar_one`, `crop_self_eq_spechtChar_one`, `crop_zero`,
  `crop_indiscrete`, `crop_eq_zero_iff`, `crop_le_crop_self`, `crop_pred_eq_crop_self`,
  `crop_succ_eq_sum_rimHook`.
- Benchmark example `m = 5`, `μ = (2, 2, 1)`: `partitionTwoTwoOne`,
  `crop_partitionTwoTwoOne_eq_zero`, `crop_partitionTwoTwoOne_three`,
  `crop_partitionTwoTwoOne_four`, `crop_partitionTwoTwoOne_five`.

## Source correspondence

- `accepted_arxiv.tex`:
  - Section 3 setup (lines 288–310): `fixedPointWeight`, `instIsNormalWeightFixedPointWeight`,
    `permRep`, `character_permRep`.
  - Section 3.1 (`\label{section.characters_Sm}`, lines 311–381):
    `spechtModuleℂ_isIrreducible`, `pairwise_isEmpty_equiv_spechtModuleℂ`,
    `card_partition_eq_card_conjClasses`, `RimHookOneChain`, `crop`,
    `partitionTwoTwoOne`, `crop_partitionTwoTwoOne_eq_zero`, `crop_partitionTwoTwoOne_three`,
    `crop_partitionTwoTwoOne_four`, `crop_partitionTwoTwoOne_five`,
    `\label{lemma.crop_0}` (`crop_eq_zero_iff`, `crop_le_crop_self`, `crop_self_eq_spechtChar_one`),
    `\label{proposition.number_standard_young_tableaux}` (`crop_self`,
    `crop_self_eq_standardCount_and_spechtChar_one`),
    `\label{remark.Crop_in_literature}` (`rimHookOneChainEquivSkewSYT`,
    `crop_eq_card_skewStandardYoungTableau`), `crop_succ_eq_sum_rimHook`,
    `crop_pred_eq_crop_self`.
-/

@[expose] public section

namespace Papers.arxiv_2305_11249

open scoped BigOperators

/-! ### 1. Fixed-Point Weight on Symmetric Groups -/

section FixedPointWeight

/-- The fixed-point weight `F(σ) = #{i ∈ Fin m | σ i = i}` on `Equiv.Perm (Fin m)`. -/
def fixedPointWeight (m : ℕ) (σ : Equiv.Perm (Fin m)) : ℕ :=
  (Finset.univ.filter fun x : Fin m ↦ σ x = x).card

theorem fixedPointWeight_def (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    fixedPointWeight m σ = (Finset.univ.filter fun x : Fin m ↦ σ x = x).card := (rfl)

@[simp, grind =]
theorem fixedPointWeight_one (m : ℕ) : fixedPointWeight m 1 = m := by
  simp [fixedPointWeight_def]

theorem fixedPointWeight_le (m : ℕ) (σ : Equiv.Perm (Fin m)) : fixedPointWeight m σ ≤ m := by
  rw [fixedPointWeight_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem fixedPointWeight_eq_m_iff (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    fixedPointWeight m σ = m ↔ σ = 1 := by
  rw [fixedPointWeight_def]
  constructor
  · intro h
    apply Equiv.Perm.ext
    intro x
    have hsub : Finset.univ.filter (fun y : Fin m ↦ σ y = y) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_univ,
        Fintype.card_fin, h])
    have hx : x ∈ Finset.univ.filter fun y : Fin m ↦ σ y = y := by
      rw [hsub]; exact Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2
  · rintro rfl
    simp

@[simp]
theorem fixedPointWeight_three : fixedPointWeight 3 = permFinThreeFixedPointWeight := (rfl)

@[simp]
theorem fixedPointWeight_inv (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    fixedPointWeight m σ⁻¹ = fixedPointWeight m σ := by
  rw [fixedPointWeight_def, fixedPointWeight_def]
  refine Finset.card_bij (fun x _ ↦ x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ h) (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (Equiv.Perm.inv_eq_iff_eq.mp hx).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.inv_eq_iff_eq.mpr hy.symm⟩, rfl⟩

@[simp]
theorem fixedPointWeight_conj (m : ℕ) (σ τ : Equiv.Perm (Fin m)) :
    fixedPointWeight m (τ * σ * τ⁻¹) = fixedPointWeight m σ := by
  rw [fixedPointWeight_def, fixedPointWeight_def]
  refine Finset.card_bij (fun x _ ↦ τ⁻¹ x) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ τ.symm.injective h) (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    simpa [Equiv.Perm.mul_apply] using congrArg τ.symm hx
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨τ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    simpa [Equiv.Perm.mul_apply] using congrArg τ hy

/-- `fixedPointWeight m` is a normal weight on `S_m = Equiv.Perm (Fin m)`. -/
instance instIsNormalWeightFixedPointWeight (m : ℕ) :
    IsNormalWeight (fixedPointWeight m) where
  inv_eq := fixedPointWeight_inv m
  conj_eq := fixedPointWeight_conj m

/-- The defining permutation representation of `S_m` on `ℂ^m`, acting by `σ • e_i = e_{σ i}`. -/
noncomputable def permRep (m : ℕ) : Representation ℂ (Equiv.Perm (Fin m)) (Fin m → ℂ) where
  toFun σ := {
    toFun f i := f (σ⁻¹ i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := by ext f i; simp
  map_mul' σ τ := by ext f i; simp

@[simp, grind =]
theorem permRep_apply (m : ℕ) (σ : Equiv.Perm (Fin m)) (f : Fin m → ℂ) (i : Fin m) :
    permRep m σ f i = f (σ⁻¹ i) := (rfl)

theorem permRep_single (m : ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    permRep m σ (Pi.single i (1 : ℂ)) = Pi.single (σ i) (1 : ℂ) := by
  ext j
  rw [permRep_apply]
  by_cases hj : σ⁻¹ j = i
  · have hj' : j = σ i := by rw [← hj]; simp
    rw [Pi.single_apply, Pi.single_apply, ite_eq_left hj, ite_eq_left hj']
  · have hj' : j ≠ σ i := fun h ↦ hj (by rw [h]; simp)
    rw [Pi.single_apply, Pi.single_apply, ite_eq_right hj, ite_eq_right hj']

/-- The character of `permRep m` equals `fixedPointWeight m`. -/
@[simp]
theorem character_permRep (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    (permRep m).character σ = (fixedPointWeight m σ : ℂ) := by
  classical
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin m)),
    Matrix.trace, fixedPointWeight_def]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    permRep_single]
  have hdiag : ∀ x : Fin m, (Pi.single (σ x) (1 : ℂ) : Fin m → ℂ) x =
      if σ x = x then 1 else 0 := fun x ↦ by
    rw [Pi.single_apply]
    by_cases hx : x = σ x
    · rw [ite_eq_left hx, ite_eq_left hx.symm]
    · rw [ite_eq_right hx, ite_eq_right (Ne.symm hx)]
  simp [hdiag, Finset.sum_boole]

/-- Every complex Specht module of `S_m` is irreducible. -/
theorem spechtModuleℂ_isIrreducible {m : ℕ} (μ : m.Partition) :
    Representation.IsIrreducible (TauCeti.spechtModuleℂ μ).ρ :=
  FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ μ)

/-- Distinct partitions of `m` yield inequivalent complex Specht representations. -/
theorem pairwise_isEmpty_equiv_spechtModuleℂ (m : ℕ) :
    Pairwise fun μ ν : m.Partition ↦
      IsEmpty (Representation.Equiv (TauCeti.spechtModuleℂ μ).ρ (TauCeti.spechtModuleℂ ν).ρ) := by
  intro μ ν hne
  refine ⟨fun e ↦ hne ((TauCeti.spechtModuleℂ_iso_iff μ ν).mp ⟨LinearEquiv.toFDRepIso
    e.toLinearEquiv fun g x ↦ ?_⟩)⟩
  have hg := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f x) (e.toIntertwiningMap.isIntertwining' g)
  simpa using hg

/-- Number of partitions of `m` equals the number of conjugacy classes of `S_m`. -/
theorem card_partition_eq_card_conjClasses (m : ℕ) :
    Nat.card m.Partition = Nat.card (ConjClasses (Equiv.Perm (Fin m))) :=
  Nat.card_congr (TauCeti.partitionEquivConjClasses m)

end FixedPointWeight

/-! ### 2. `Crop(μ, k)`, Standard Skew Tableaux, and Kostka Numbers -/

section Crop

theorem rowLen_ofPartition_indiscrete (n i : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).rowLen i = if i = 0 then n else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.indiscrete_parts hn.ne',
      Multiset.sort_singleton]
    cases i <;> simp

theorem mem_ofPartition_indiscrete_iff {n i j : ℕ} :
    (i, j) ∈ YoungDiagram.ofPartition (Nat.Partition.indiscrete n) ↔ i = 0 ∧ j < n := by
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_ofPartition_indiscrete]
  split_ifs with hi <;> simp [hi]

theorem ofPartition_indiscrete_le_iff {n : ℕ} {D : YoungDiagram} :
    YoungDiagram.ofPartition (Nat.Partition.indiscrete n) ≤ D ↔ n ≤ D.rowLen 0 := by
  constructor
  · intro hle
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le _
    · have hmem : (0, n - 1) ∈ YoungDiagram.ofPartition (Nat.Partition.indiscrete n) :=
        mem_ofPartition_indiscrete_iff.mpr ⟨rfl, Nat.sub_lt hn Nat.one_pos⟩
      have := YoungDiagram.mem_iff_lt_rowLen.mp (hle hmem)
      omega
  · intro hlen c hc
    rw [mem_ofPartition_indiscrete_iff] at hc
    rw [YoungDiagram.mem_iff_lt_rowLen, hc.1]
    exact hc.2.trans_le hlen

/-- A progressive removal of `k` rim hooks of length `1` reducing a Young diagram `D` to the
single-row Young diagram of length `D.card - k`. -/
@[ext]
structure RimHookOneChain (D : YoungDiagram) (k : ℕ) where
  /-- Sequence of diagrams at steps `0, …, k`. -/
  steps : Fin (k + 1) → YoungDiagram
  /-- Initial diagram is `D`. -/
  start : steps 0 = D
  /-- Final diagram is the single-row diagram `(D.card - k)`. -/
  finish : steps (Fin.last k) = YoungDiagram.ofPartition (Nat.Partition.indiscrete (D.card - k))
  /-- Each step removes a rim hook of size `1`. -/
  step : ∀ i : Fin k, YoungDiagram.IsRimHook (steps i.castSucc) (steps i.succ) ∧
    (steps i.succ).card + 1 = (steps i.castSucc).card

private lemma rimHookOneChain_le {D : YoungDiagram} {k : ℕ} (d : RimHookOneChain D k)
    (j : Fin (k + 1)) : d.steps j ≤ D := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact d.start.symm ▸ le_rfl
  | succ j ih => exact (d.step ⟨j, by omega⟩).1.le.trans (ih (by omega))

private lemma rimHookOneChain_card {D : YoungDiagram} {k : ℕ} (d : RimHookOneChain D k)
    (j : Fin (k + 1)) : (d.steps j).card + j.1 = D.card := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => simp [d.start]
  | succ j ih =>
    have hcard := (d.step ⟨j, by omega⟩).2
    have hprev := ih (by omega)
    change (d.steps ⟨j + 1, hj⟩).card + 1 = (d.steps ⟨j, by omega⟩).card at hcard
    change (d.steps ⟨j, by omega⟩).card + j = D.card at hprev
    dsimp only
    omega

/-- Finiteness of `RimHookOneChain D k`. -/
instance instFiniteRimHookOneChain (D : YoungDiagram) (k : ℕ) :
    Finite (RimHookOneChain D k) := by
  have : Finite (Set.Iic D) := D.finite_Iic
  refine Finite.of_injective (β := Fin (k + 1) → Set.Iic D)
    (fun d j ↦ ⟨d.steps j, rimHookOneChain_le d j⟩) fun d₁ d₂ h ↦
    RimHookOneChain.ext (funext fun j ↦ congrArg Subtype.val (congrFun h j))

/-- Canonical `Fintype` structure on `RimHookOneChain D k`. -/
noncomputable instance instFintypeRimHookOneChain (D : YoungDiagram) (k : ℕ) :
    Fintype (RimHookOneChain D k) := .ofFinite _

/-- `Crop(μ, k)`: the number of ways to reduce `YD(μ)` to the single-row diagram `(m - k)` by
progressive removal of `k` rim hooks of size `1`. Equals `0` automatically when `k > m`. -/
noncomputable def crop {m : ℕ} (μ : m.Partition) (k : ℕ) : ℕ :=
  Fintype.card (RimHookOneChain (YoungDiagram.ofPartition μ) k)

theorem crop_def {m : ℕ} (μ : m.Partition) (k : ℕ) :
    crop μ k = Fintype.card (RimHookOneChain (YoungDiagram.ofPartition μ) k) := (rfl)

/-- For `m < k`, `crop μ k = 0`. -/
theorem crop_eq_zero_of_lt {m k : ℕ} (μ : m.Partition) (hk : m < k) : crop μ k = 0 := by
  rw [crop_def, Fintype.card_eq_zero_iff]
  refine ⟨fun d ↦ ?_⟩
  have h := rimHookOneChain_card d (Fin.last k)
  rw [Fin.val_last, YoungDiagram.card_ofPartition] at h
  omega

private lemma rimHookOneChain_antitone {D : YoungDiagram} {k : ℕ} (d : RimHookOneChain D k)
    {i j : Fin (k + 1)} (hij : i ≤ j) : d.steps j ≤ d.steps i := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  change i ≤ j at hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    exact (d.step ⟨j, by omega⟩).1.le.trans (ih (by omega))

private lemma rimHookOneChain_step_sdiff {D : YoungDiagram} {k : ℕ} (d : RimHookOneChain D k)
    (i : Fin k) : ∃ c : ℕ × ℕ, YoungDiagram.IsCorner (d.steps i.castSucc) c ∧
      d.steps i.succ = YoungDiagram.erase (d.steps i.castSucc) c ∧
      (d.steps i.castSucc).cells \ (d.steps i.succ).cells = {c} := by
  obtain ⟨c, hc, heq⟩ := (d.step i).1.exists_isCorner_of_card_succ (d.step i).2
  refine ⟨c, hc, heq, ?_⟩
  ext x
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, heq, hc.mem_erase_iff, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ by_contra fun hne ↦ h2 ⟨h1, hne⟩,
    by rintro rfl; exact ⟨hc.mem, fun ⟨_, hne⟩ ↦ hne rfl⟩⟩

private lemma mem_sdiff_rimHookOneChain_exists {D : YoungDiagram} {k : ℕ}
    (d : RimHookOneChain D k) {c : ℕ × ℕ}
    (hc : c ∈ D.cells \ (d.steps (Fin.last k)).cells) :
    ∃! i : Fin k, c ∈ (d.steps i.castSucc).cells ∧ c ∉ (d.steps i.succ).cells := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hc
  have h0 : c ∈ d.steps 0 := by rw [d.start]; exact hc.1
  have hlast : c ∉ d.steps (Fin.last k) := hc.2
  have hex : ∃ n : ℕ, ∃ hn : n < k, c ∉ d.steps ⟨n + 1, by omega⟩ := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ n : ℕ, ∀ hn : n ≤ k, c ∈ d.steps ⟨n, by omega⟩ := by
      intro n hn
      induction n with
      | zero => exact h0
      | succ n _ => exact hnone n (by omega)
    exact hlast (hall k le_rfl)
  let n := Nat.find hex
  obtain ⟨hn_lt, hn_not⟩ := Nat.find_spec hex
  have hn_mem : c ∈ d.steps ⟨n, by omega⟩ := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · have hidx : (⟨n, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext hn0
      rw [hidx]; exact h0
    · by_contra hnot
      have hsub : (⟨n - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨n, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      exact Nat.find_min hex (Nat.sub_lt hn_pos Nat.one_pos)
        ⟨by omega, fun hm ↦ hnot (hsub ▸ hm)⟩
  refine ⟨⟨n, hn_lt⟩, ⟨hn_mem, hn_not⟩, fun i ⟨hi1, hi2⟩ ↦ ?_⟩
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hi2 (rimHookOneChain_antitone d (show i.succ ≤ ⟨n, by omega⟩ from hlt) hn_mem)
  · exact hn_not (rimHookOneChain_antitone d
      (show (⟨n, by omega⟩ : Fin k).succ ≤ i.castSucc from hgt) hi1)

private noncomputable def chainToSkewSYT {D : YoungDiagram} {k : ℕ} (hk : k ≤ D.card)
    (hle : YoungDiagram.ofPartition (Nat.Partition.indiscrete (D.card - k)) ≤ D)
    (d : RimHookOneChain D k) :
    TauCeti.SkewStandardYoungTableau
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete (D.card - k))) D := by
  classical
  let I := YoungDiagram.ofPartition (Nat.Partition.indiscrete (D.card - k))
  have hIcard : D.card - I.card = k := by
    dsimp only [I]
    rw [YoungDiagram.card_ofPartition]
    omega
  have hlast : d.steps (Fin.last k) = I := d.finish
  let idx (c : ↥(D.cells \ I.cells)) : Fin k :=
    (mem_sdiff_rimHookOneChain_exists d (by simpa [← hlast] using c.2)).choose
  let f : ↥(D.cells \ I.cells) → Fin k := fun c ↦
    ⟨k - 1 - (idx c).1, by have := (idx c).isLt; omega⟩
  have hf_spec (c : ↥(D.cells \ I.cells)) :
      c.1 ∈ (d.steps (idx c).castSucc).cells ∧ c.1 ∉ (d.steps (idx c).succ).cells :=
    (mem_sdiff_rimHookOneChain_exists d (by simpa [← hlast] using c.2)).choose_spec.1
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hidx : idx a = idx b := by
      ext
      have ha := (idx a).isLt
      have hb := (idx b).isLt
      have hval := congrArg Fin.val hab
      dsimp only [f] at hval
      omega
    obtain ⟨_, _, _, hsdiff⟩ := rimHookOneChain_step_sdiff d (idx a)
    have ha_mem : a.1 ∈ (d.steps (idx a).castSucc).cells \ (d.steps (idx a).succ).cells :=
      Finset.mem_sdiff.mpr (hf_spec a)
    have hb_mem : b.1 ∈ (d.steps (idx a).castSucc).cells \ (d.steps (idx a).succ).cells :=
      Finset.mem_sdiff.mpr (hidx ▸ hf_spec b)
    rw [hsdiff, Finset.mem_singleton] at ha_mem hb_mem
    exact Subtype.ext (ha_mem.trans hb_mem.symm)
  have hcard_eq : Fintype.card ↥(D.cells \ I.cells) = Fintype.card (Fin k) := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hle),
      Fintype.card_fin]
    exact hIcard
  let e : ↥(D.cells \ I.cells) ≃ Fin (D.card - I.card) :=
    (Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩)).trans
      (finCongr hIcard.symm)
  have hmono_order : ∀ (a b : ↥(D.cells \ I.cells)),
      a.1.1 ≤ b.1.1 → a.1.2 ≤ b.1.2 → a.1 ≠ b.1 → e a < e b := by
    intro a b h1 h2 hne
    have ha := hf_spec a
    have hb := hf_spec b
    have hlt_idx : (idx b).1 < (idx a).1 := by
      by_contra hle_idx
      have hne_idx : (idx a).1 ≠ (idx b).1 := by
        intro heq
        have hib_eq : idx a = idx b := Fin.ext heq
        obtain ⟨_, _, _, hsdiff⟩ := rimHookOneChain_step_sdiff d (idx a)
        have ha_s : a.1 ∈ (d.steps (idx a).castSucc).cells \ (d.steps (idx a).succ).cells :=
          Finset.mem_sdiff.mpr ha
        have hb_s : b.1 ∈ (d.steps (idx a).castSucc).cells \ (d.steps (idx a).succ).cells :=
          Finset.mem_sdiff.mpr (hib_eq ▸ hb)
        rw [hsdiff, Finset.mem_singleton] at ha_s hb_s
        exact hne (ha_s.trans hb_s.symm)
      have hle_step : (idx a).succ ≤ (idx b).castSucc := by
        change (idx a).1 + 1 ≤ (idx b).1; omega
      have hb_in : b.1 ∈ d.steps (idx a).succ :=
        rimHookOneChain_antitone d hle_step ((YoungDiagram.mem_cells _).mp hb.1)
      exact ha.2 ((YoungDiagram.mem_cells _).mpr ((d.steps (idx a).succ).up_left_mem h1 h2 hb_in))
    change (f a).1 < (f b).1
    dsimp only [f]
    have ha_lt := (idx a).isLt
    have hb_lt := (idx b).isLt
    omega
  exact
    { le := hle
      labeling := e
      row_strict' := fun a b hi hj ↦ hmono_order a b hi.le hj.le (fun h ↦ by simp [h] at hj)
      col_strict' := fun a b hj hi ↦ hmono_order a b hi.le hj.le (fun h ↦ by simp [h] at hi) }

private noncomputable def skewSYTToChain {D : YoungDiagram} {k : ℕ} (hk : k ≤ D.card)
    (T : TauCeti.SkewStandardYoungTableau
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete (D.card - k))) D) :
    RimHookOneChain D k := by
  classical
  let I := YoungDiagram.ofPartition (Nat.Partition.indiscrete (D.card - k))
  have hIcard : D.card - I.card = k := by
    dsimp only [I]
    rw [YoungDiagram.card_ofPartition]
    omega
  let S (r : ℕ) : Finset (ℕ × ℕ) :=
    D.cells.filter fun c ↦ c ∈ I ∨ ∃ hc : c ∈ D.cells \ I.cells, (T ⟨c, hc⟩).val < r
  have hlow (r : ℕ) : IsLowerSet (S r : Set (ℕ × ℕ)) := by
    intro b a hab hb
    change b ∈ S r at hb
    change a ∈ S r
    simp only [S, Finset.mem_filter, YoungDiagram.mem_cells] at hb ⊢
    have haD : a ∈ D := D.up_left_mem hab.1 hab.2 hb.1
    refine ⟨haD, ?_⟩
    rcases hb.2 with hbI | ⟨hbD, hbr⟩
    · exact Or.inl (I.up_left_mem hab.1 hab.2 hbI)
    · by_cases haI : a ∈ I
      · exact Or.inl haI
      · right
        have haS : a ∈ D.cells \ I.cells := Finset.mem_sdiff.mpr ⟨haD, haI⟩
        refine ⟨haS, ?_⟩
        have hmidD : (a.1, b.2) ∈ D := D.up_left_mem hab.1 le_rfl hb.1
        have hmidI : (a.1, b.2) ∉ I := fun hm ↦ haI (I.up_left_mem le_rfl hab.2 hm)
        have hmidS : (a.1, b.2) ∈ D.cells \ I.cells := Finset.mem_sdiff.mpr ⟨hmidD, hmidI⟩
        have h1 : (T ⟨a, haS⟩).val ≤ (T ⟨(a.1, b.2), hmidS⟩).val := by
          by_cases heq : a.2 = b.2
          · exact le_of_eq (congrArg (fun x ↦ (T x).val) (Subtype.ext (Prod.ext rfl heq)))
          · exact (T.row_strict ⟨a, haS⟩ ⟨(a.1, b.2), hmidS⟩ rfl
              (lt_of_le_of_ne hab.2 heq)).le
        have h2 : (T ⟨(a.1, b.2), hmidS⟩).val ≤ (T ⟨b, hbD⟩).val := by
          by_cases heq : a.1 = b.1
          · exact le_of_eq (congrArg (fun x ↦ (T x).val) (Subtype.ext (Prod.ext heq rfl)))
          · exact (T.col_strict ⟨(a.1, b.2), hmidS⟩ ⟨b, hbD⟩ rfl
              (lt_of_le_of_ne hab.1 heq)).le
        exact lt_of_le_of_lt (h1.trans h2) hbr
  let d (j : Fin (k + 1)) : YoungDiagram := YoungDiagram.mk (S (k - j.1)) (hlow _)
  have hd0 : d 0 = D := by
    ext c
    change c ∈ S (k - (0 : Fin (k + 1)).1) ↔ c ∈ D
    rw [Fin.val_zero, Nat.sub_zero, Finset.mem_filter, YoungDiagram.mem_cells]
    refine ⟨And.left, fun hcD ↦ ⟨hcD, ?_⟩⟩
    by_cases hcI : c ∈ I
    · exact Or.inl hcI
    · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨hcD, hcI⟩,
        lt_of_lt_of_eq (T ⟨c, Finset.mem_sdiff.mpr ⟨hcD, hcI⟩⟩).isLt hIcard⟩
  have hdlast : d (Fin.last k) = I := by
    ext c
    change c ∈ S (k - (Fin.last k).1) ↔ c ∈ I
    rw [Fin.val_last, Nat.sub_self, Finset.mem_filter, YoungDiagram.mem_cells]
    refine ⟨fun ⟨_, hc⟩ ↦ hc.elim id fun ⟨_, hlt⟩ ↦ absurd hlt (Nat.not_lt_zero _),
      fun hcI ↦ ⟨T.le hcI, Or.inl hcI⟩⟩
  have hdstep (i : Fin k) : YoungDiagram.IsRimHook (d i.castSucc) (d i.succ) ∧
      (d i.succ).card + 1 = (d i.castSucc).card := by
    have hi_lt : i.1 < k := i.isLt
    let val : Fin (D.card - I.card) := ⟨k - 1 - i.1, by omega⟩
    let c := (T.labeling.symm val).1
    have hc_sdiff : c ∈ D.cells \ I.cells := (T.labeling.symm val).2
    have hc_D : c ∈ D := (Finset.mem_sdiff.mp hc_sdiff).1
    have hc_I : c ∉ I := (Finset.mem_sdiff.mp hc_sdiff).2
    have hc_val : (T ⟨c, hc_sdiff⟩).val = k - 1 - i.1 :=
      congrArg Fin.val (T.labeling.apply_symm_apply val)
    have hc_corner : YoungDiagram.IsCorner (d i.castSucc) c := by
      refine (YoungDiagram.isCorner_def _ _).mpr ⟨?_, ?_, ?_⟩
      · change c ∈ S (k - i.castSucc.1)
        refine Finset.mem_filter.mpr ⟨hc_D, Or.inr ⟨hc_sdiff, ?_⟩⟩
        rw [hc_val, Fin.val_castSucc]; omega
      · intro hmem
        change (c.1, c.2 + 1) ∈ S (k - i.castSucc.1) at hmem
        rcases (Finset.mem_filter.mp hmem).2 with hI | ⟨hD, hlt⟩
        · exact hc_I (I.up_left_mem le_rfl (Nat.le_succ _) hI)
        · have hrow := T.row_strict ⟨c, hc_sdiff⟩ ⟨(c.1, c.2 + 1), hD⟩ rfl (Nat.lt_succ_self _)
          change (T ⟨c, hc_sdiff⟩).val < (T ⟨(c.1, c.2 + 1), hD⟩).val at hrow
          rw [Fin.val_castSucc] at hlt
          omega
      · intro hmem
        change (c.1 + 1, c.2) ∈ S (k - i.castSucc.1) at hmem
        rcases (Finset.mem_filter.mp hmem).2 with hI | ⟨hD, hlt⟩
        · exact hc_I (I.up_left_mem (Nat.le_succ _) le_rfl hI)
        · have hcol := T.col_strict ⟨c, hc_sdiff⟩ ⟨(c.1 + 1, c.2), hD⟩ rfl (Nat.lt_succ_self _)
          change (T ⟨c, hc_sdiff⟩).val < (T ⟨(c.1 + 1, c.2), hD⟩).val at hcol
          rw [Fin.val_castSucc] at hlt
          omega
    have herase : d i.succ = YoungDiagram.erase (d i.castSucc) c := by
      ext x
      simp only [YoungDiagram.mem_cells, hc_corner.mem_erase_iff]
      change x ∈ S (k - i.succ.1) ↔ x ∈ S (k - i.castSucc.1) ∧ x ≠ c
      simp only [S, Finset.mem_filter, YoungDiagram.mem_cells, Fin.val_succ, Fin.val_castSucc]
      constructor
      · rintro ⟨hxD, hxI | ⟨hxS, hxlt⟩⟩
        · exact ⟨⟨hxD, Or.inl hxI⟩, fun hxc ↦ hc_I (hxc ▸ hxI)⟩
        · refine ⟨⟨hxD, Or.inr ⟨hxS, by omega⟩⟩, fun hxc ↦ ?_⟩
          have heq : (⟨x, hxS⟩ : ↥(D.cells \ I.cells)) = ⟨c, hc_sdiff⟩ := Subtype.ext hxc
          rw [heq, hc_val] at hxlt
          omega
      · rintro ⟨⟨hxD, hxI | ⟨hxS, hxlt⟩⟩, hne⟩
        · exact ⟨hxD, Or.inl hxI⟩
        · refine ⟨hxD, Or.inr ⟨hxS, ?_⟩⟩
          have hne_val : (T ⟨x, hxS⟩).val ≠ k - 1 - i.1 := by
            intro heq
            have hT : T.labeling ⟨x, hxS⟩ = val := Fin.ext heq
            exact hne (congrArg Subtype.val (T.labeling.injective
              (hT.trans (T.labeling.apply_symm_apply val).symm)))
          omega
    rw [herase]
    exact ⟨hc_corner.isRimHook_erase, hc_corner.card_erase⟩
  exact ⟨d, hd0, hdlast, hdstep⟩

/-- Canonical equivalence between length-`1` rim-hook removal chains reducing `D` to
`YD(D.card - k)` and standard skew Young tableaux of shape `D / (D.card - k)`. -/
@[no_expose] noncomputable def rimHookOneChainEquivSkewSYT (D : YoungDiagram) {k : ℕ}
    (hk : k ≤ D.card) :
    RimHookOneChain D k ≃
      TauCeti.SkewStandardYoungTableau
        (YoungDiagram.ofPartition (Nat.Partition.indiscrete (D.card - k))) D := by
  classical
  let I := YoungDiagram.ofPartition (Nat.Partition.indiscrete (D.card - k))
  by_cases hle : I ≤ D
  · refine
      { toFun := chainToSkewSYT hk hle
        invFun := skewSYTToChain hk
        left_inv := fun d ↦ ?_
        right_inv := fun T ↦ ?_ }
    · refine RimHookOneChain.ext (funext fun j ↦ ?_)
      refine YoungDiagram.ext (Finset.ext fun c ↦ ?_)
      change c ∈ (skewSYTToChain hk (chainToSkewSYT hk hle d)).steps j ↔ c ∈ d.steps j
      have hlast : d.steps (Fin.last k) = I := d.finish
      dsimp only [skewSYTToChain]
      change c ∈ D.cells.filter _ ↔ c ∈ d.steps j
      rw [Finset.mem_filter, YoungDiagram.mem_cells]
      constructor
      · rintro ⟨_, hcI | ⟨hcD, hlt⟩⟩
        · exact rimHookOneChain_antitone d (Fin.le_last j) (by rw [hlast]; exact hcI)
        · have hc_sdiff : c ∈ D.cells \ (d.steps (Fin.last k)).cells := by rwa [hlast]
          set i := (mem_sdiff_rimHookOneChain_exists d hc_sdiff).choose
          have hi_spec := (mem_sdiff_rimHookOneChain_exists d hc_sdiff).choose_spec.1
          change k - 1 - i.1 < k - j.1 at hlt
          have hij : j ≤ i.castSucc := by change j.1 ≤ i.1; have := i.isLt; omega
          exact rimHookOneChain_antitone d hij ((YoungDiagram.mem_cells _).mp hi_spec.1)
      · intro hc
        refine ⟨rimHookOneChain_le d j hc, ?_⟩
        by_cases hcI : c ∈ I
        · exact Or.inl hcI
        · have hcD : c ∈ D.cells \ I.cells := Finset.mem_sdiff.mpr ⟨rimHookOneChain_le d j hc, hcI⟩
          right; refine ⟨hcD, ?_⟩
          have hc_sdiff : c ∈ D.cells \ (d.steps (Fin.last k)).cells := by rwa [hlast]
          set i := (mem_sdiff_rimHookOneChain_exists d hc_sdiff).choose
          have hi_spec := (mem_sdiff_rimHookOneChain_exists d hc_sdiff).choose_spec.1
          have hji : j.1 ≤ i.1 := by
            by_contra hlt_ji
            have hle_step : i.succ ≤ j := by change i.1 + 1 ≤ j.1; omega
            exact hi_spec.2 ((YoungDiagram.mem_cells _).mpr
              (rimHookOneChain_antitone d hle_step hc))
          change k - 1 - i.1 < k - j.1
          have := i.isLt
          omega
    · apply TauCeti.SkewStandardYoungTableau.ext
      intro c
      apply Fin.ext
      have hIcard : D.card - I.card = k := by
        dsimp only [I]; rw [YoungDiagram.card_ofPartition]; omega
      set d' := skewSYTToChain hk T
      have hlast' : d'.steps (Fin.last k) = I := d'.finish
      have hc_sdiff : c.1 ∈ D.cells \ (d'.steps (Fin.last k)).cells := by
        rw [hlast']; exact c.2
      set i := (mem_sdiff_rimHookOneChain_exists d' hc_sdiff).choose
      have hi_spec := (mem_sdiff_rimHookOneChain_exists d' hc_sdiff).choose_spec.1
      have h1 : (T c).val < k - i.1 := by
        have hm := hi_spec.1
        change c.1 ∈ D.cells.filter _ at hm
        rw [Finset.mem_filter, YoungDiagram.mem_cells] at hm
        rcases hm.2 with hI | ⟨_, hlt⟩
        · exact absurd hI (Finset.mem_sdiff.mp c.2).2
        · rw [Fin.val_castSucc] at hlt
          exact hlt
      have h2 : ¬ (T c).val < k - (i.1 + 1) := by
        have hm := hi_spec.2
        change ¬ c.1 ∈ D.cells.filter _ at hm
        rw [Finset.mem_filter, YoungDiagram.mem_cells] at hm
        exact fun hlt ↦ hm ⟨(Finset.mem_sdiff.mp c.2).1,
          Or.inr ⟨c.2, by rw [Fin.val_succ]; exact hlt⟩⟩
      have hi_lt : i.1 < k := i.isLt
      have hTc : (T c).val < k := lt_of_lt_of_eq (T c).isLt hIcard
      change k - 1 - i.1 = (T c).val
      omega
  · have : IsEmpty (RimHookOneChain D k) :=
      ⟨fun d ↦ hle (by dsimp only [I]; rw [← d.finish]; exact rimHookOneChain_le d (Fin.last k))⟩
    have : IsEmpty (TauCeti.SkewStandardYoungTableau I D) := ⟨fun T ↦ hle T.le⟩
    exact Equiv.equivOfIsEmpty _ _

/-- `Crop(μ, k)` equals the number of standard skew Young tableaux of shape `μ / (m - k)` when
`k ≤ m`. -/
theorem crop_eq_card_skewStandardYoungTableau {m k : ℕ} (μ : m.Partition) (hk : k ≤ m) :
    crop μ k = Fintype.card (TauCeti.SkewStandardYoungTableau
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete (m - k)))
      (YoungDiagram.ofPartition μ)) := by
  have heq : (YoungDiagram.ofPartition μ).card - k = m - k := by
    rw [YoungDiagram.card_ofPartition μ]
  rw [crop_def, ← heq]
  exact Fintype.card_congr (rimHookOneChainEquivSkewSYT (YoungDiagram.ofPartition μ)
    ((YoungDiagram.card_ofPartition μ).symm ▸ hk))

/-- `Crop(μ, m)` equals the number of standard Young tableaux of shape `μ`. -/
theorem crop_self {m : ℕ} (μ : m.Partition) :
    crop μ m = TauCeti.standardCount (YoungDiagram.ofPartition μ) := by
  have hbot : YoungDiagram.ofPartition (Nat.Partition.indiscrete 0) = ⊥ := by
    refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_)
    simp only [YoungDiagram.mem_cells, YoungDiagram.cells_bot, Finset.notMem_empty, iff_false]
    rw [mem_ofPartition_indiscrete_iff]
    omega
  rw [crop_eq_card_skewStandardYoungTableau μ le_rfl, Nat.sub_self, hbot,
    Fintype.card_congr (TauCeti.SkewStandardYoungTableau.botEquiv (YoungDiagram.ofPartition μ)),
    TauCeti.standardCount_def]

/-- `Crop(μ, m)` equals both the number of standard Young tableaux of shape `μ` and the character
degree `spechtChar μ 1`. -/
theorem crop_self_eq_standardCount_and_spechtChar_one {m : ℕ} (μ : m.Partition) :
    (crop μ m : ℤ) = TauCeti.standardCount (YoungDiagram.ofPartition μ) ∧
      (TauCeti.standardCount (YoungDiagram.ofPartition μ) : ℤ) = TauCeti.spechtChar μ 1 := by
  refine ⟨congrArg Nat.cast (crop_self μ), ?_⟩
  rw [← TauCeti.finrank_spechtModule, TauCeti.spechtChar_one]

/-- `Crop(μ, m)` equals the character degree `spechtChar μ 1`. -/
theorem crop_self_eq_spechtChar_one {m : ℕ} (μ : m.Partition) :
    (crop μ m : ℤ) = TauCeti.spechtChar μ 1 :=
  (crop_self_eq_standardCount_and_spechtChar_one μ).1.trans
    (crop_self_eq_standardCount_and_spechtChar_one μ).2

/-- `Crop(μ, 0)` is `1` if `μ` is the single-row partition `(m)` and `0` otherwise. -/
theorem crop_zero {m : ℕ} (μ : m.Partition) :
    crop μ 0 = if μ = Nat.Partition.indiscrete m then 1 else 0 := by
  classical
  rw [crop_def]
  by_cases hμ : μ = Nat.Partition.indiscrete m
  · subst hμ
    rw [ite_eq_left rfl, Fintype.card_eq_one_iff]
    refine ⟨⟨fun _ ↦ YoungDiagram.ofPartition (Nat.Partition.indiscrete m),
      rfl, by rw [YoungDiagram.card_ofPartition, Nat.sub_zero],
      fun i ↦ Fin.elim0 i⟩, fun d ↦ ?_⟩
    refine RimHookOneChain.ext (funext fun i ↦ ?_)
    rw [Fin.eq_zero i, d.start]
  · rw [ite_eq_right hμ, Fintype.card_eq_zero_iff]
    refine ⟨fun d ↦ hμ (YoungDiagram.ofPartition_injective ?_)⟩
    have h0 := d.start
    have hlast := d.finish
    rw [Fin.last_zero, YoungDiagram.card_ofPartition, Nat.sub_zero] at hlast
    exact h0.symm.trans hlast

private noncomputable def lexSkewSYT {I D : YoungDiagram} (hle : I ≤ D) :
    TauCeti.SkewStandardYoungTableau I D :=
  let S := D.cells \ I.cells
  let eToLex : ↥S ≃ ↥(S.image toLex) :=
    { toFun x := ⟨toLex x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun y := ⟨ofLex y.1, by
        obtain ⟨z, hz, hy⟩ := Finset.mem_image.mp y.2
        simpa [← hy] using hz⟩
      left_inv _ := Subtype.ext rfl
      right_inv _ := Subtype.ext rfl }
  let hcard : (S.image toLex).card = D.card - I.card := by
    rw [Finset.card_image_of_injective _ toLex.injective,
      Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hle)]
  let iso := (S.image toLex).orderIsoOfFin hcard
  { le := hle
    labeling := eToLex.trans iso.symm.toEquiv
    row_strict' := fun a b hi hj ↦ by
      change iso.symm ⟨toLex a.1, _⟩ < iso.symm ⟨toLex b.1, _⟩
      rw [OrderIso.lt_iff_lt]
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨hi, hj⟩)
    col_strict' := fun a b hj hi ↦ by
      change iso.symm ⟨toLex a.1, _⟩ < iso.symm ⟨toLex b.1, _⟩
      rw [OrderIso.lt_iff_lt]
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hi) }

/-- For `k ≤ m`, `Crop((m), k) = 1`. -/
theorem crop_indiscrete {m k : ℕ} (hk : k ≤ m) :
    crop (Nat.Partition.indiscrete m) k = 1 := by
  rw [crop_eq_card_skewStandardYoungTableau _ hk]
  set I := YoungDiagram.ofPartition (Nat.Partition.indiscrete (m - k))
  set D := YoungDiagram.ofPartition (Nat.Partition.indiscrete m)
  have hle : I ≤ D := fun c hc ↦ by
    rw [mem_ofPartition_indiscrete_iff] at hc ⊢
    exact ⟨hc.1, by omega⟩
  have hrow0 : ∀ x : ↥(D.cells \ I.cells), x.1.1 = 0 := fun x ↦ by
    have hx : x.1 ∈ D := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp x.2).1
    exact (mem_ofPartition_indiscrete_iff.mp hx).1
  have hlt_iff : ∀ (U : TauCeti.SkewStandardYoungTableau I D) (x y : ↥(D.cells \ I.cells)),
      U x < U y ↔ x.1.2 < y.1.2 := fun U x y ↦ by
    constructor
    · intro hU
      rcases lt_trichotomy x.1.2 y.1.2 with hlt | heq | hgt
      · exact hlt
      · have hxy : x = y := Subtype.ext (Prod.ext ((hrow0 x).trans (hrow0 y).symm) heq)
        subst hxy
        exact absurd hU (lt_irrefl _)
      · exact absurd (U.row_strict y x ((hrow0 y).trans (hrow0 x).symm) hgt) (asymm hU)
    · exact fun hlt ↦ U.row_strict x y ((hrow0 x).trans (hrow0 y).symm) hlt
  have hcard_fin : ∀ (n : ℕ) (a : Fin n),
      (Finset.univ.filter fun y : Fin n ↦ y < a).card = a.val := fun n a ↦ by
    rw [← Finset.card_range a.val]
    refine Finset.card_bij (fun y _ ↦ y.val)
      (fun y hy ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans a.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
  have hval_eq : ∀ (U : TauCeti.SkewStandardYoungTableau I D) (c : ↥(D.cells \ I.cells)),
      (U c).val = (Finset.univ.filter fun x : ↥(D.cells \ I.cells) ↦ x.1.2 < c.1.2).card :=
    fun U c ↦ by
      rw [← hcard_fin (D.card - I.card) (U c)]
      refine Finset.card_bij (fun y _ ↦ U.labeling.symm y)
        (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hlt_iff U (U.labeling.symm y) c).mp (by
            have hy2 := (Finset.mem_filter.mp hy).2
            rwa [show U (U.labeling.symm y) = y from U.labeling.apply_symm_apply y])⟩)
        (fun _ _ _ _ h ↦ U.labeling.symm.injective h)
        (fun x hx ↦ ⟨U.labeling x,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hlt_iff U x c).mpr (Finset.mem_filter.mp hx).2⟩,
          U.labeling.symm_apply_apply x⟩)
  refine Fintype.card_eq_one_iff.mpr ⟨lexSkewSYT hle, fun T ↦ ?_⟩
  apply TauCeti.SkewStandardYoungTableau.ext
  intro c
  exact Fin.ext ((hval_eq T c).trans (hval_eq (lexSkewSYT hle) c).symm)

/-- For `k ≤ m`, `Crop(μ, k) = 0` iff the first row of `YD(μ)` has length `< m - k`. -/
theorem crop_eq_zero_iff {m k : ℕ} (μ : m.Partition) (hk : k ≤ m) :
    crop μ k = 0 ↔ (YoungDiagram.ofPartition μ).rowLen 0 < m - k := by
  rw [crop_eq_card_skewStandardYoungTableau μ hk]
  set I := YoungDiagram.ofPartition (Nat.Partition.indiscrete (m - k))
  set D := YoungDiagram.ofPartition μ
  constructor
  · intro hzero
    by_contra hnot
    have hle : I ≤ D := ofPartition_indiscrete_le_iff.mpr (not_lt.mp hnot)
    rw [Fintype.card_eq_zero_iff] at hzero
    exact hzero.false (lexSkewSYT hle)
  · intro hlt
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun T ↦ (not_le.mpr hlt) (ofPartition_indiscrete_le_iff.mp T.le)⟩

/-- Equivalent all-rows form of `crop_eq_zero_iff`: for `k ≤ m`, `crop μ k = 0` if and only if
every row of `YoungDiagram.ofPartition μ` has length strictly less than `m - k`. -/
theorem crop_eq_zero_iff_forall_rowLen {m k : ℕ} (μ : m.Partition) (hk : k ≤ m) :
    crop μ k = 0 ↔ ∀ i : ℕ, (YoungDiagram.ofPartition μ).rowLen i < m - k := by
  rw [crop_eq_zero_iff μ hk]
  exact ⟨fun h i ↦ lt_of_le_of_lt ((YoungDiagram.ofPartition μ).rowLen_anti 0 i (Nat.zero_le i)) h,
    fun h ↦ h 0⟩

/-- `Crop(μ, k) ≤ Crop(μ, m)` for all `k`. -/
theorem crop_le_crop_self {m k : ℕ} (μ : m.Partition) : crop μ k ≤ crop μ m := by
  classical
  rcases lt_or_ge m k with hk | hk
  · rw [crop_eq_zero_of_lt μ hk]; exact Nat.zero_le _
  · rw [crop_eq_card_skewStandardYoungTableau μ hk, crop_self, TauCeti.standardCount_def]
    set I := YoungDiagram.ofPartition (Nat.Partition.indiscrete (m - k))
    set D := YoungDiagram.ofPartition μ
    by_cases hle : I ≤ D
    · have hIcard : I.card = m - k := YoungDiagram.card_ofPartition _
      have hDcard : D.card = m := YoungDiagram.card_ofPartition μ
      have hcard_eq : D.card - I.card = k := by rw [hDcard, hIcard]; omega
      let extend : TauCeti.SkewStandardYoungTableau I D → TauCeti.StandardYoungTableau D := fun T ↦
        { toTableau :=
            { toFun c := if hc : c.1 ∈ I then
                  ⟨c.1.2, lt_of_lt_of_eq
                    ((mem_ofPartition_indiscrete_iff.mp hc).2.trans_le (Nat.sub_le m k))
                    hDcard.symm⟩
                else
                  ⟨(m - k) + (T ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).val, by
                    have hlt : (T ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).val < k :=
                      lt_of_lt_of_eq (T _).isLt hcard_eq
                    exact lt_of_lt_of_eq (by omega) hDcard.symm⟩
              invFun x := if hx : x.1 < m - k then
                  ⟨(0, x.1), hle (mem_ofPartition_indiscrete_iff.mpr ⟨rfl, hx⟩)⟩
                else
                  let y := T.labeling.symm ⟨x.1 - (m - k), by
                    have hlt := lt_of_lt_of_eq x.isLt hDcard
                    rw [hcard_eq]; omega⟩
                  ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
              left_inv c := by
                apply Subtype.ext
                by_cases hc : c.1 ∈ I
                · obtain ⟨hc0, hc1⟩ := mem_ofPartition_indiscrete_iff.mp hc
                  dsimp only
                  rw [dite_eq_left hc, dite_eq_left hc1]
                  exact Prod.ext hc0.symm rfl
                · have hge : ¬ (m - k + (T ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).val < m - k) := by
                    omega
                  dsimp only
                  rw [dite_eq_right hc, dite_eq_right hge]
                  have hfin : (⟨m - k + (T ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).val - (m - k),
                      by rw [Nat.add_sub_cancel_left]; exact (T _).isLt⟩ :
                      Fin (D.card - I.card)) =
                      T.labeling ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩ := by
                    apply Fin.ext
                    change m - k + (T ⟨c.1, _⟩).val - (m - k) = (T ⟨c.1, _⟩).val
                    omega
                  rw [hfin, T.labeling.symm_apply_apply]
              right_inv x := by
                apply Fin.ext
                have hxlt := lt_of_lt_of_eq x.isLt hDcard
                by_cases hx : x.1 < m - k
                · have hmem : (0, x.1) ∈ I := mem_ofPartition_indiscrete_iff.mpr ⟨rfl, hx⟩
                  dsimp only
                  rw [dite_eq_left hx, dite_eq_left hmem]
                · dsimp only
                  rw [dite_eq_right hx]
                  set y := T.labeling.symm ⟨x.1 - (m - k), by rw [hcard_eq]; omega⟩
                  have hyI : y.1 ∉ I := (Finset.mem_sdiff.mp y.2).2
                  rw [dite_eq_right hyI]
                  have hy_eq : (T y).val = x.1 - (m - k) :=
                    congrArg Fin.val (T.labeling.apply_symm_apply ⟨x.1 - (m - k),
                      by rw [hcard_eq]; omega⟩)
                  dsimp only
                  rw [show (⟨y.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp y.2).1, hyI⟩⟩ :
                      ↥(D.cells \ I.cells)) = y from Subtype.ext rfl, hy_eq]
                  exact Nat.add_sub_cancel' (not_lt.mp hx) }
          row_strict' := fun {i j1 j2} hj hcell ↦ by
            have h1 := D.up_left_mem le_rfl hj.le hcell
            dsimp only [Equiv.coe_fn_mk]
            by_cases hm2 : (i, j2) ∈ I
            · have hm1 := I.up_left_mem le_rfl hj.le hm2
              rw [dite_eq_left hm1, dite_eq_left hm2]
              exact hj
            · by_cases hm1 : (i, j1) ∈ I
              · rw [dite_eq_left hm1, dite_eq_right hm2]
                have := (mem_ofPartition_indiscrete_iff.mp hm1).2
                change j1 < m - k + (T ⟨(i, j2), Finset.mem_sdiff.mpr ⟨hcell, hm2⟩⟩).val
                omega
              · rw [dite_eq_right hm1, dite_eq_right hm2]
                exact Nat.add_lt_add_left
                  (T.row_strict ⟨(i, j1), Finset.mem_sdiff.mpr ⟨h1, hm1⟩⟩
                    ⟨(i, j2), Finset.mem_sdiff.mpr ⟨hcell, hm2⟩⟩ rfl hj) (m - k)
          col_strict' := fun {i1 i2 j} hi hcell ↦ by
            have h1 := D.up_left_mem hi.le le_rfl hcell
            dsimp only [Equiv.coe_fn_mk]
            by_cases hm2 : (i2, j) ∈ I
            · have := (mem_ofPartition_indiscrete_iff.mp hm2).1; omega
            · by_cases hm1 : (i1, j) ∈ I
              · rw [dite_eq_left hm1, dite_eq_right hm2]
                have := (mem_ofPartition_indiscrete_iff.mp hm1).2
                change j < m - k + (T ⟨(i2, j), Finset.mem_sdiff.mpr ⟨hcell, hm2⟩⟩).val
                omega
              · rw [dite_eq_right hm1, dite_eq_right hm2]
                exact Nat.add_lt_add_left
                  (T.col_strict ⟨(i1, j), Finset.mem_sdiff.mpr ⟨h1, hm1⟩⟩
                    ⟨(i2, j), Finset.mem_sdiff.mpr ⟨hcell, hm2⟩⟩ rfl hi) (m - k) }
      refine Fintype.card_le_of_injective extend fun T₁ T₂ h ↦ ?_
      apply TauCeti.SkewStandardYoungTableau.ext
      intro c
      apply Fin.ext
      have hc := congrArg (fun S ↦ (S ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩).val) h
      have hcI : c.1 ∉ I := (Finset.mem_sdiff.mp c.2).2
      change (if hc : c.1 ∈ I then (⟨c.1.2, _⟩ : Fin D.card)
          else ⟨m - k + (T₁ ⟨c.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp c.2).1, hc⟩⟩).val,
            _⟩).val =
        (if hc : c.1 ∈ I then (⟨c.1.2, _⟩ : Fin D.card)
          else ⟨m - k + (T₂ ⟨c.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp c.2).1, hc⟩⟩).val,
            _⟩).val at hc
      have hc_eq : (⟨c.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp c.2).1, hcI⟩⟩ :
          ↥(D.cells \ I.cells)) = c := Subtype.ext rfl
      rw [dite_eq_right hcI, dite_eq_right hcI] at hc
      dsimp only at hc
      rw [hc_eq] at hc
      omega
    · have : IsEmpty (TauCeti.SkewStandardYoungTableau I D) := ⟨fun T ↦ hle T.le⟩
      rw [Fintype.card_eq_zero]
      exact Nat.zero_le _

private lemma zero_zero_mem_of_card_pos {D : YoungDiagram} (hD : 0 < D.card) :
    ((0, 0) : ℕ × ℕ) ∈ D := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hD
  exact D.up_left_mem (Nat.zero_le _) (Nat.zero_le _) ((YoungDiagram.mem_cells _).mp hc)

private lemma mem_ofPartition_indiscrete_one_iff (c : ℕ × ℕ) :
    c ∈ YoungDiagram.ofPartition (Nat.Partition.indiscrete 1) ↔ c = (0, 0) := by
  rcases c with ⟨i, j⟩
  rw [mem_ofPartition_indiscrete_iff, Prod.mk.injEq]
  omega

private lemma card_ofPartition_indiscrete_one :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)).card = 1 :=
  YoungDiagram.card_ofPartition _

private lemma sub_card_ofPartition_indiscrete_one (D : YoungDiagram) :
    D.card - (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)).card = D.card - 1 := by
  rw [card_ofPartition_indiscrete_one]

private lemma standardYoungTableau_zero_zero_eq_zero {D : YoungDiagram} (hD : 0 < D.card)
    (S : TauCeti.StandardYoungTableau D) :
    (S ⟨(0, 0), zero_zero_mem_of_card_pos hD⟩).val = 0 := by
  have h00D := zero_zero_mem_of_card_pos hD
  rcases hc0_eq : S.toTableau.symm ⟨0, hD⟩ with ⟨⟨a, b⟩, hc⟩
  have hc0 : (S ⟨(a, b), hc⟩).val = 0 := by
    have h := congrArg Fin.val (S.toTableau.apply_symm_apply ⟨0, hD⟩)
    rw [hc0_eq] at h
    exact h
  by_contra hne0
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨rfl, rfl⟩
    exact hne0 hc0
  have hcD : (a, b) ∈ D := (YoungDiagram.mem_cells _).mp hc
  have hlt_00 : (S ⟨(0, 0), h00D⟩).val < (S ⟨(a, b), hc⟩).val := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hb : 0 < b := Nat.pos_of_ne_zero (hab_ne.resolve_left (not_not.mpr rfl))
      exact S.row_strict hb hcD
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · exact S.col_strict ha hcD
      · have hmid : (0, b) ∈ D := D.up_left_mem (Nat.zero_le _) le_rfl hcD
        exact (S.row_strict hb hmid).trans (S.col_strict ha hcD)
  omega

private noncomputable def skewSingletonToStd {D : YoungDiagram} (hD : 0 < D.card)
    (T : TauCeti.SkewStandardYoungTableau
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)) D) :
    TauCeti.StandardYoungTableau D := by
  classical
  let I := YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)
  have h00D := zero_zero_mem_of_card_pos hD
  refine
    { toTableau :=
        { toFun c := if hc : c.1 ∈ I then ⟨0, hD⟩
            else ⟨(T ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).val + 1, by
              have hlt := lt_of_lt_of_eq (T ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).isLt
                (sub_card_ofPartition_indiscrete_one D)
              omega⟩
          invFun x := if hx : x.1 = 0 then ⟨(0, 0), h00D⟩
            else
              let y := T.labeling.symm ⟨x.1 - 1, by
                have hxlt := x.isLt
                have hpos : 0 < x.1 := Nat.pos_of_ne_zero hx
                exact lt_of_lt_of_eq (by omega) (sub_card_ofPartition_indiscrete_one D).symm⟩
              ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
          left_inv c := by
            apply Subtype.ext
            by_cases hc : c.1 ∈ I
            · dsimp only
              rw [dite_eq_left hc, dite_eq_left rfl]
              exact ((mem_ofPartition_indiscrete_one_iff c.1).mp hc).symm
            · have hne : (T ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).val + 1 ≠ 0 := by omega
              dsimp only
              rw [dite_eq_right hc, dite_eq_right hne]
              have hfin : (⟨(T ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).val + 1 - 1, by
                  rw [Nat.add_sub_cancel]; exact (T _).isLt⟩ :
                  Fin (D.card - I.card)) =
                  T.labeling ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩ := by
                apply Fin.ext
                exact Nat.add_sub_cancel _ 1
              rw [hfin, T.labeling.symm_apply_apply]
          right_inv x := by
            apply Fin.ext
            have hxlt := x.isLt
            by_cases hx : x.1 = 0
            · have hmem : ((0, 0) : ℕ × ℕ) ∈ I :=
                (mem_ofPartition_indiscrete_one_iff _).mpr rfl
              dsimp only
              rw [dite_eq_left hx, dite_eq_left hmem]
              exact hx.symm
            · have hpos : 0 < x.1 := Nat.pos_of_ne_zero hx
              dsimp only
              rw [dite_eq_right hx]
              have hsublt : x.1 - 1 < D.card - I.card :=
                lt_of_lt_of_eq (by omega) (sub_card_ofPartition_indiscrete_one D).symm
              set y := T.labeling.symm ⟨x.1 - 1, hsublt⟩
              have hyI : y.1 ∉ I := (Finset.mem_sdiff.mp y.2).2
              rw [dite_eq_right hyI]
              have hy_eq : (T y).val = x.1 - 1 :=
                congrArg Fin.val (T.labeling.apply_symm_apply ⟨x.1 - 1, hsublt⟩)
              dsimp only
              rw [show (⟨y.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp y.2).1, hyI⟩⟩ :
                  ↥(D.cells \ I.cells)) = y from Subtype.ext rfl, hy_eq]
              omega }
      row_strict' := fun {i j1 j2} hj hcell ↦ by
        have h1 := D.up_left_mem le_rfl hj.le hcell
        dsimp only [Equiv.coe_fn_mk]
        by_cases hm2 : (i, j2) ∈ I
        · rw [mem_ofPartition_indiscrete_one_iff, Prod.mk.injEq] at hm2; omega
        · by_cases hm1 : (i, j1) ∈ I
          · rw [dite_eq_left hm1, dite_eq_right hm2]
            exact Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _)
          · rw [dite_eq_right hm1, dite_eq_right hm2]
            exact Nat.add_lt_add_right
              (T.row_strict ⟨(i, j1), Finset.mem_sdiff.mpr ⟨h1, hm1⟩⟩
                ⟨(i, j2), Finset.mem_sdiff.mpr ⟨hcell, hm2⟩⟩ rfl hj) 1
      col_strict' := fun {i1 i2 j} hi hcell ↦ by
        have h1 := D.up_left_mem hi.le le_rfl hcell
        dsimp only [Equiv.coe_fn_mk]
        by_cases hm2 : (i2, j) ∈ I
        · rw [mem_ofPartition_indiscrete_one_iff, Prod.mk.injEq] at hm2; omega
        · by_cases hm1 : (i1, j) ∈ I
          · rw [dite_eq_left hm1, dite_eq_right hm2]
            exact Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _)
          · rw [dite_eq_right hm1, dite_eq_right hm2]
            exact Nat.add_lt_add_right
              (T.col_strict ⟨(i1, j), Finset.mem_sdiff.mpr ⟨h1, hm1⟩⟩
                ⟨(i2, j), Finset.mem_sdiff.mpr ⟨hcell, hm2⟩⟩ rfl hi) 1 }

private lemma skewSingletonToStd_apply_zero {D : YoungDiagram} (hD : 0 < D.card)
    (T : TauCeti.SkewStandardYoungTableau
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)) D) :
    (skewSingletonToStd hD T ⟨(0, 0), zero_zero_mem_of_card_pos hD⟩).val = 0 := by
  classical
  change (if _ : ((0, 0) : ℕ × ℕ) ∈ YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)
    then (⟨0, hD⟩ : Fin D.card) else _).val = 0
  rw [dite_eq_left ((mem_ofPartition_indiscrete_one_iff (0, 0)).mpr rfl)]

private lemma skewSingletonToStd_apply_not_mem {D : YoungDiagram} (hD : 0 < D.card)
    (T : TauCeti.SkewStandardYoungTableau
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)) D)
    (c : ↥D.cells) (hcI : c.1 ∉ YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)) :
    (skewSingletonToStd hD T c).val =
      (T ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hcI⟩⟩).val + 1 := by
  classical
  change (if hc : c.1 ∈ YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)
    then (⟨0, hD⟩ : Fin D.card)
    else ⟨(T ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).val + 1, _⟩).val = _
  rw [dite_eq_right hcI]

private noncomputable def stdToSkewSingleton {D : YoungDiagram} (hD : 0 < D.card)
    (S : TauCeti.StandardYoungTableau D) :
    TauCeti.SkewStandardYoungTableau
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)) D := by
  classical
  let I := YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)
  have h00D := zero_zero_mem_of_card_pos hD
  have hle : I ≤ D := fun c hc ↦ (mem_ofPartition_indiscrete_one_iff c).mp hc ▸ h00D
  have hmin0 := standardYoungTableau_zero_zero_eq_zero hD S
  have hpos_cell : ∀ {c : ℕ × ℕ} (hcD : c ∈ D.cells) (hcI : c ∉ I),
      0 < (S ⟨c, hcD⟩).val := fun {c} hcD hcI ↦ by
    have hc_ne : c ≠ (0, 0) := fun heq ↦ hcI ((mem_ofPartition_indiscrete_one_iff c).mpr heq)
    by_contra hz
    have h0 : (S ⟨c, hcD⟩).val = (S ⟨(0, 0), h00D⟩).val := by rw [hmin0]; omega
    exact hc_ne (congrArg Subtype.val (S.injective (Fin.ext h0)))
  refine
    { le := hle
      labeling :=
        { toFun c := ⟨(S ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩).val - 1, by
            have hlt := (S ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩).isLt
            have hpos := hpos_cell (Finset.mem_sdiff.mp c.2).1 (Finset.mem_sdiff.mp c.2).2
            exact lt_of_lt_of_eq (by omega) (sub_card_ofPartition_indiscrete_one D).symm⟩
          invFun x :=
            have hx1 : x.1 + 1 < D.card := by
              have hlt := lt_of_lt_of_eq x.isLt (sub_card_ofPartition_indiscrete_one D)
              omega
            let y := S.toTableau.symm ⟨x.1 + 1, hx1⟩
            ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, fun hyI ↦ by
              have hy00 : y.1 = (0, 0) := (mem_ofPartition_indiscrete_one_iff y.1).mp hyI
              have hyS : y = ⟨(0, 0), h00D⟩ := Subtype.ext hy00
              have heq : (S y).val = x.1 + 1 :=
                congrArg Fin.val (S.toTableau.apply_symm_apply ⟨x.1 + 1, hx1⟩)
              rw [hyS, hmin0] at heq
              omega⟩⟩
          left_inv c := by
            apply Subtype.ext
            have hpos := hpos_cell (Finset.mem_sdiff.mp c.2).1 (Finset.mem_sdiff.mp c.2).2
            dsimp only
            have hfin : (⟨(S ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩).val - 1 + 1, by
                have hlt := (S ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩).isLt
                omega⟩ : Fin D.card) =
                S.toTableau ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩ :=
              Fin.ext (Nat.sub_add_cancel hpos)
            exact congrArg (fun x : ↥D.cells ↦ x.1)
              ((congrArg S.toTableau.symm hfin).trans
                (S.toTableau.symm_apply_apply ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩))
          right_inv x := by
            apply Fin.ext
            have hx1 : x.1 + 1 < D.card := by
              have hlt := lt_of_lt_of_eq x.isLt (sub_card_ofPartition_indiscrete_one D)
              omega
            have heq : (S ⟨(S.toTableau.symm ⟨x.1 + 1, hx1⟩).1,
                (S.toTableau.symm ⟨x.1 + 1, hx1⟩).2⟩).val = x.1 + 1 :=
              congrArg Fin.val (S.toTableau.apply_symm_apply ⟨x.1 + 1, hx1⟩)
            dsimp only
            rw [heq]
            exact Nat.add_sub_cancel x.1 1 }
      row_strict' := fun ⟨⟨i₁, j₁⟩, ha⟩ ⟨⟨i₂, j₂⟩, hb⟩ hi hj ↦ by
        dsimp at hi hj
        subst i₂
        have hpos := hpos_cell (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2
        have hlt := S.row_strict hj (Finset.mem_sdiff.mp hb).1
        exact Fin.mk_lt_mk.mpr (Nat.sub_lt_sub_right hpos hlt)
      col_strict' := fun ⟨⟨i₁, j₁⟩, ha⟩ ⟨⟨i₂, j₂⟩, hb⟩ hj hi ↦ by
        dsimp at hi hj
        subst j₂
        have hpos := hpos_cell (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2
        have hlt := S.col_strict hi (Finset.mem_sdiff.mp hb).1
        exact Fin.mk_lt_mk.mpr (Nat.sub_lt_sub_right hpos hlt) }

private lemma stdToSkewSingleton_apply {D : YoungDiagram} (hD : 0 < D.card)
    (S : TauCeti.StandardYoungTableau D)
    (c : ↥(D.cells \ (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)).cells)) :
    (stdToSkewSingleton hD S c).val = (S ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩).val - 1 := rfl

/-- Equivalence between standard skew Young tableaux of shape `D / (1)` and standard Young
tableaux of shape `D` for a nonempty Young diagram `D`. -/
@[no_expose] noncomputable def skewSingletonZeroEquiv {D : YoungDiagram} (hD : 0 < D.card) :
    TauCeti.SkewStandardYoungTableau
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)) D ≃
      TauCeti.StandardYoungTableau D := by
  classical
  let I := YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)
  have h00D := zero_zero_mem_of_card_pos hD
  refine
    { toFun := skewSingletonToStd hD
      invFun := stdToSkewSingleton hD
      left_inv T := by
        apply TauCeti.SkewStandardYoungTableau.ext
        intro c
        apply Fin.ext
        have hcI : c.1 ∉ I := (Finset.mem_sdiff.mp c.2).2
        rw [stdToSkewSingleton_apply,
          skewSingletonToStd_apply_not_mem hD T ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩ hcI]
        rw [show (⟨c.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp c.2).1, hcI⟩⟩ :
            ↥(D.cells \ I.cells)) = c from Subtype.ext rfl]
        exact Nat.add_sub_cancel (T c).val 1
      right_inv S := by
        apply TauCeti.StandardYoungTableau.ext
        intro c
        apply Fin.ext
        by_cases hcI : c.1 ∈ I
        · obtain rfl : c = ⟨(0, 0), h00D⟩ :=
            Subtype.ext ((mem_ofPartition_indiscrete_one_iff c.1).mp hcI)
          rw [skewSingletonToStd_apply_zero, standardYoungTableau_zero_zero_eq_zero hD]
        · have hne : c.1 ≠ (0, 0) :=
            fun heq ↦ hcI ((mem_ofPartition_indiscrete_one_iff c.1).mpr heq)
          have hpos : 0 < (S c).val := by
            by_contra hz
            have h0 : (S c).val = (S ⟨(0, 0), h00D⟩).val := by
              rw [standardYoungTableau_zero_zero_eq_zero hD S]; omega
            exact hne (congrArg Subtype.val (S.injective (Fin.ext h0)))
          rw [skewSingletonToStd_apply_not_mem hD (stdToSkewSingleton hD S) c hcI,
            stdToSkewSingleton_apply]
          rw [show (⟨c.1, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mpr ⟨c.2, hcI⟩)).1⟩ :
              ↥D.cells) = c from Subtype.ext rfl]
          exact Nat.sub_add_cancel hpos }

/-- Extending a chain reducing `μ` to the single-box diagram `(1)` to the empty diagram is
unique, so `Crop(μ, m - 1) = Crop(μ, m)`. -/
theorem crop_pred_eq_crop_self {m : ℕ} (μ : m.Partition) : crop μ (m - 1) = crop μ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · have hsub : m - (m - 1) = 1 := by omega
    rw [crop_eq_card_skewStandardYoungTableau μ (Nat.sub_le m 1), hsub, crop_self,
      TauCeti.standardCount_def]
    refine Fintype.card_congr (skewSingletonZeroEquiv ?_)
    simpa [YoungDiagram.card_ofPartition] using hm

/-- Single-box rim-hook recursion for `Crop(μ, k + 1)` over subpartitions obtained by removing
one cell. -/
theorem crop_succ_eq_sum_rimHook {m k : ℕ} (hk : k + 1 ≤ m) (μ : m.Partition)
    [DecidablePred fun τ : (m - 1).Partition ↦
      (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ)] :
    crop μ (k + 1) =
      ∑ τ ∈ Finset.univ.filter (fun τ : (m - 1).Partition ↦
        (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ)), crop τ k := by
  classical
  have hcard_step : ∀ d : RimHookOneChain (YoungDiagram.ofPartition μ) (k + 1),
      (d.steps 1).card = m - 1 := fun d ↦ by
    have hc := (d.step 0).2
    rw [show (0 : Fin (k + 1)).castSucc = 0 from rfl, show (0 : Fin (k + 1)).succ = 1 from rfl,
      d.start, YoungDiagram.card_ofPartition] at hc
    omega
  let firstStep (d : RimHookOneChain (YoungDiagram.ofPartition μ) (k + 1)) :
      (m - 1).Partition :=
    (d.steps 1).toPartition (hcard_step d)
  have hfirst_ofPartition (d : RimHookOneChain (YoungDiagram.ofPartition μ) (k + 1)) :
      YoungDiagram.ofPartition (firstStep d) = d.steps 1 :=
    YoungDiagram.ofPartition_toPartition (hcard_step d)
  have hfirst_rim (d : RimHookOneChain (YoungDiagram.ofPartition μ) (k + 1)) :
      (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition (firstStep d)) := by
    have hs := (d.step 0).1
    rw [show (0 : Fin (k + 1)).castSucc = 0 from rfl,
      show (0 : Fin (k + 1)).succ = 1 from rfl, d.start, ← hfirst_ofPartition d] at hs
    exact hs
  rw [crop_def, ← Fintype.card_congr (Equiv.sigmaFiberEquiv firstStep), Fintype.card_sigma,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases hrim : (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ)
  · rw [ite_eq_left hrim, crop_def]
    refine Fintype.card_congr
        { toFun d :=
            { steps j := d.1.steps j.succ
              start := by rw [Fin.succ_zero_eq_one, ← hfirst_ofPartition d.1, d.2]
              finish := by
                have hkm : (YoungDiagram.ofPartition μ).card - (k + 1) =
                    (YoungDiagram.ofPartition τ).card - k := by
                  rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
                  omega
                rw [Fin.succ_last, d.1.finish, hkm]
              step i := d.1.step i.succ }
          invFun d' :=
            ⟨{ steps := Fin.cons (YoungDiagram.ofPartition μ) d'.steps
               start := rfl
               finish := by
                 have hkm : (YoungDiagram.ofPartition τ).card - k =
                     (YoungDiagram.ofPartition μ).card - (k + 1) := by
                   rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
                   omega
                 rw [show Fin.last (k + 1) = (Fin.last k).succ from rfl, Fin.cons_succ, d'.finish,
                   hkm]
               step i := by
                 refine Fin.cases ?_ (fun j ↦ ?_) i
                 · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, d'.start]
                   refine ⟨hrim, ?_⟩
                   rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
                   omega
                 · simpa only [Fin.castSucc_succ, Fin.cons_succ] using d'.step j },
             YoungDiagram.ofPartition_injective (by
               simpa [hfirst_ofPartition] using d'.start)⟩
          left_inv d := by
            apply Subtype.ext
            refine RimHookOneChain.ext (funext fun i ↦ ?_)
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · exact d.1.start.symm
            · rfl
          right_inv d' := RimHookOneChain.ext rfl }
  · rw [ite_eq_right hrim, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨d, hd⟩ ↦ hrim (hd ▸ hfirst_rim d)⟩

/-! ### 3. Benchmark Example `m = 5, μ = (2, 2, 1)` -/

/-- The partition `(2, 2, 1)` of `5`. -/
def partitionTwoTwoOne : (5 : ℕ).Partition where
  parts := ({2, 2, 1} : Multiset ℕ)
  parts_pos {a} ha := by simp at ha; omega
  parts_sum := by decide

theorem sort_parts_partitionTwoTwoOne :
    partitionTwoTwoOne.parts.sort (· ≥ ·) = [2, 2, 1] := by
  have hsorted : ([2, 2, 1] : List ℕ).SortedGE :=
    List.sortedGE_iff_pairwise.mpr (by decide)
  have hperm : List.Perm (partitionTwoTwoOne.parts.sort (· ≥ ·)) [2, 2, 1] := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    rfl
  exact hperm.eq_of_sortedGE (Multiset.pairwise_sort _ _).sortedGE hsorted

theorem rowLen_zero_partitionTwoTwoOne :
    (YoungDiagram.ofPartition partitionTwoTwoOne).rowLen 0 = 2 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_partitionTwoTwoOne]
  rfl

/-- For `μ = (2, 2, 1)`, `Crop(μ, k) = 0` for `k = 0, 1, 2`. -/
theorem crop_partitionTwoTwoOne_eq_zero {k : ℕ} (hk : k ≤ 2) :
    crop partitionTwoTwoOne k = 0 := by
  rw [crop_eq_zero_iff partitionTwoTwoOne (by omega), rowLen_zero_partitionTwoTwoOne]
  omega

/-- For `μ = (2, 2, 1)`, `Crop(μ, 3) = 2`. -/
theorem crop_partitionTwoTwoOne_three : crop partitionTwoTwoOne 3 = 2 := by
  rw [crop_eq_card_skewStandardYoungTableau partitionTwoTwoOne (by omega)]
  set D := YoungDiagram.ofPartition partitionTwoTwoOne
  set I := YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)
  have hrow0 : D.rowLen 0 = 2 := rowLen_zero_partitionTwoTwoOne
  have hrow1 : D.rowLen 1 = 2 := by
    rw [YoungDiagram.rowLen_ofPartition, sort_parts_partitionTwoTwoOne]; rfl
  have hrow2 : D.rowLen 2 = 1 := by
    rw [YoungDiagram.rowLen_ofPartition, sort_parts_partitionTwoTwoOne]; rfl
  have hrow3 : ∀ i ≥ 3, D.rowLen i = 0 := fun i hi ↦ by
    rw [YoungDiagram.rowLen_ofPartition, sort_parts_partitionTwoTwoOne]
    exact List.getD_eq_default _ _ (by simp; omega)
  have hc10 : (1, 0) ∈ D.cells \ I.cells := Finset.mem_sdiff.mpr
    ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow1]; omega),
     mt mem_ofPartition_indiscrete_iff.mp (by omega)⟩
  have hc11 : (1, 1) ∈ D.cells \ I.cells := Finset.mem_sdiff.mpr
    ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow1]; omega),
     mt mem_ofPartition_indiscrete_iff.mp (by omega)⟩
  have hc20 : (2, 0) ∈ D.cells \ I.cells := Finset.mem_sdiff.mpr
    ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow2]; omega),
     mt mem_ofPartition_indiscrete_iff.mp (by omega)⟩
  have hmem_iff : ∀ c : ℕ × ℕ,
      c ∈ D.cells \ I.cells ↔ c = (1, 0) ∨ c = (1, 1) ∨ c = (2, 0) := by
    intro ⟨i, j⟩
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen, mem_ofPartition_indiscrete_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hj, hnot⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
      · rw [hrow0] at hj; exact absurd ⟨rfl, hj⟩ hnot
      · rw [hrow1] at hj; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp
      · rw [hrow2] at hj
        obtain rfl : j = 0 := by omega
        simp
      · rw [hrow3 i hi] at hj; omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by rw [hrow1]; omega, by omega⟩
      · exact ⟨by rw [hrow1]; omega, by omega⟩
      · exact ⟨by rw [hrow2]; omega, by omega⟩
  have hle : I ≤ D := ofPartition_indiscrete_le_iff.mpr (by rw [hrow0])
  have hcard : D.card - I.card = 3 := by
    change (YoungDiagram.ofPartition partitionTwoTwoOne).card -
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)).card = 3
    rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
  have hvals : ∀ (T : TauCeti.SkewStandardYoungTableau I D),
      (T ⟨(1, 0), hc10⟩).val = 0 ∧
        (((T ⟨(1, 1), hc11⟩).val = 1 ∧ (T ⟨(2, 0), hc20⟩).val = 2) ∨
         ((T ⟨(1, 1), hc11⟩).val = 2 ∧ (T ⟨(2, 0), hc20⟩).val = 1)) := by
    intro T
    have hlt1 : (T ⟨(1, 0), hc10⟩).val < (T ⟨(1, 1), hc11⟩).val :=
      T.row_strict ⟨(1, 0), hc10⟩ ⟨(1, 1), hc11⟩ rfl Nat.zero_lt_one
    have hlt2 : (T ⟨(1, 0), hc10⟩).val < (T ⟨(2, 0), hc20⟩).val :=
      T.col_strict ⟨(1, 0), hc10⟩ ⟨(2, 0), hc20⟩ rfl Nat.one_lt_two
    have hne12 : (T ⟨(1, 1), hc11⟩).val ≠ (T ⟨(2, 0), hc20⟩).val := fun h ↦ by
      have hsub := T.labeling.injective (Fin.ext (show _ = _ from h))
      have := congrArg (fun x : ↥(D.cells \ I.cells) ↦ x.1.1) hsub
      dsimp at this; omega
    have hb0 := lt_of_lt_of_eq (T ⟨(1, 0), hc10⟩).isLt hcard
    have hb1 := lt_of_lt_of_eq (T ⟨(1, 1), hc11⟩).isLt hcard
    have hb2 := lt_of_lt_of_eq (T ⟨(2, 0), hc20⟩).isLt hcard
    omega
  let mkT (flag : Bool) : TauCeti.SkewStandardYoungTableau I D :=
    { le := hle
      labeling :=
        { toFun c := if c.1 = (1, 0) then ⟨0, by rw [hcard]; omega⟩
            else if c.1 = (1, 1) then
              ⟨if flag then 1 else 2, by rw [hcard]; cases flag <;> simp⟩
            else ⟨if flag then 2 else 1, by rw [hcard]; cases flag <;> simp⟩
          invFun x := if x.1 = 0 then ⟨(1, 0), hc10⟩
            else if x.1 = 1 then if flag then ⟨(1, 1), hc11⟩ else ⟨(2, 0), hc20⟩
            else if flag then ⟨(2, 0), hc20⟩ else ⟨(1, 1), hc11⟩
          left_inv c := by
            apply Subtype.ext
            rcases (hmem_iff c.1).mp c.2 with hc | hc | hc <;> cases flag <;> simp [hc]
          right_inv x := by
            apply Fin.ext
            have hx := lt_of_lt_of_eq x.isLt hcard
            cases flag <;> rcases (by omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with h | h | h <;>
              simp [h] }
      row_strict' := fun ⟨a, ha'⟩ ⟨b, hb'⟩ ha hb ↦ by
        dsimp only at ha hb ⊢
        rcases (hmem_iff a).mp ha' with h1 | h1 | h1 <;>
        rcases (hmem_iff b).mp hb' with h2 | h2 | h2 <;>
        simp [h1, h2] at ha hb
        cases flag <;> simp [h1, h2]
      col_strict' := fun ⟨a, ha'⟩ ⟨b, hb'⟩ hb ha ↦ by
        dsimp only at ha hb ⊢
        rcases (hmem_iff a).mp ha' with h1 | h1 | h1 <;>
        rcases (hmem_iff b).mp hb' with h2 | h2 | h2 <;>
        simp [h1, h2] at ha hb
        cases flag <;> simp [h1, h2] }
  have hmk_10 (flag : Bool) : (mkT flag ⟨(1, 0), hc10⟩).val = 0 := rfl
  have hmk_11 (flag : Bool) : (mkT flag ⟨(1, 1), hc11⟩).val = if flag then 1 else 2 := rfl
  have hmk_20 (flag : Bool) : (mkT flag ⟨(2, 0), hc20⟩).val = if flag then 2 else 1 := rfl
  rw [← Fintype.card_bool]
  refine Fintype.card_congr
    { toFun T := decide ((T ⟨(1, 1), hc11⟩).val = 1)
      invFun flag := mkT flag
      left_inv T := by
        apply TauCeti.SkewStandardYoungTableau.ext
        intro c
        apply Fin.ext
        obtain ⟨h0, h12⟩ := hvals T
        rcases (hmem_iff c.1).mp c.2 with hc | hc | hc
        · obtain rfl : c = ⟨(1, 0), hc10⟩ := Subtype.ext hc
          rw [h0, hmk_10]
        · obtain rfl : c = ⟨(1, 1), hc11⟩ := Subtype.ext hc
          rcases h12 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1, hmk_11]
        · obtain rfl : c = ⟨(2, 0), hc20⟩ := Subtype.ext hc
          rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hmk_20]
      right_inv flag := by
        cases flag <;> simp [hmk_11] }

/-- For `μ = (2, 2, 1)`, `Crop(μ, 5) = 5`. -/
theorem crop_partitionTwoTwoOne_five : crop partitionTwoTwoOne 5 = 5 := by
  rw [crop_self, ← TauCeti.finrank_spechtModule, Nat.Partition.finrank_spechtModule_five,
    sort_parts_partitionTwoTwoOne]
  rfl

/-- For `μ = (2, 2, 1)`, `Crop(μ, 4) = 5`. -/
theorem crop_partitionTwoTwoOne_four : crop partitionTwoTwoOne 4 = 5 := by
  rw [show (4 : ℕ) = 5 - 1 from rfl, crop_pred_eq_crop_self, crop_partitionTwoTwoOne_five]

end Crop

end Papers.arxiv_2305_11249
