module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gallup, "The Grothendieck Ring of
   Certain Non-Noetherian Group-Graded Algebras via $K$-Series", arXiv:2304.06932 (v1),
   https://arxiv.org/abs/2304.06932. Original paper copyright (c) 2023 Nathaniel Gallup, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06932.ConeSeries
public import Papers.arxiv_2304_06932.LinearTopology
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Abel

/-!
# The `Z`-Adic Topology on Formal Cone Laurent Series

This module constructs the `Z`-adic filtration and `Z`-adic linear topology on the formal cone
Laurent series ring `BDFSeries Q` (`ℤ[[Q]]{Γ}`) as a module over its cone power series subring
`ConeSeries Q` (`ℤ[[Q]]`), proves Hausdorffness and uniqueness of net and series limits, and
establishes series convergence criteria and the monomial expansion of generating series of BDF
families from `arXiv:2304.06932v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.06932».coneSeriesSubtype_injective`: injectivity of the subring inclusion
  `(ConeSeries Q).subtype : ConeSeries Q →+* BDFSeries Q`, equipping `BDFSeries Q` with its
  canonical `ConeSeries Q`-algebra and `ConeSeries Q`-module structures.
* `Papers.«arxiv-2304.06932».coneIic` and `Papers.«arxiv-2304.06932».coneIicSet`: cone downward
  intervals `(-∞, g]` and `(-∞, U]` in `Γ`.
* `Papers.«arxiv-2304.06932».zSubmoduleSingle`, `Papers.«arxiv-2304.06932».FinsetConeDir`, and
  `Papers.«arxiv-2304.06932».zSubmodule`: the `ConeSeries Q`-submodules `Z_g` and `Z_U` of series
  supported away from `(-∞, g]` and `(-∞, U]`, indexed by the directed preorder of finite subsets
  of `Γ`, satisfying `zSubmodule Q U = ⨅ u ∈ U.val, zSubmoduleSingle Q u`.
* `Papers.«arxiv-2304.06932».zAdicFiltration` and `Papers.«arxiv-2304.06932».zAdicTopology`: the
  directed filtration `U ↦ Z_U` and induced `Z`-adic linear topology on `BDFSeries Q`.
* `Papers.«arxiv-2304.06932».iInf_zSubmodule_eq_bot`,
  `Papers.«arxiv-2304.06932».t2Space_zAdicTopology`,
  `Papers.«arxiv-2304.06932».zAdicTopology_tendsto_unique`, and
  `Papers.«arxiv-2304.06932».zAdicTopology_hasSum_unique`: vanishing intersection `⋂_U Z_U = 0`,
  Hausdorffness of `zAdicTopology Q`, and uniqueness of net and series limits.
* `Papers.«arxiv-2304.06932».hasSum_zAdicTopology_iff`,
  `Papers.«arxiv-2304.06932».hasSum_zAdicTopology_of_locallyFinite`,
  `Papers.«arxiv-2304.06932».hasSum_mul_left_of_mem_coneSeries`, and
  `Papers.«arxiv-2304.06932».hasSum_tPow_of_isBDFFamily`: coefficientwise and locally finite
  series convergence criteria, multiplication of convergent series by elements of `ConeSeries Q`,
  and convergence of `∑ i, t^(g i)` to `BDFSeries.ofBDFFamily Q g hg`.

## Source correspondence

* Section 10.3, `ℤ[[Q]]`-module structure and intervals `(-∞, g]`, `(-∞, U]`:
  `coneSeriesSubtype_injective`, `coneIic`, `coneIicSet`.
* Section 10.3, Proposition 27 (`Z_g` is a `ℤ[[Q]]`-submodule) and `Z_U = ⋂_{u ∈ U} Z_u`:
  `zSubmoduleSingle`, `zSubmoduleSet`, `zSubmodule`, `zSubmodule_eq_iInf`.
* Section 10.3, Proposition 28 (`𝒫_fin(Γ)` is directed and `U ↦ Z_U` is a directed filtration):
  `FinsetConeDir`, `zAdicFiltration`, `zAdicTopology`.
* Section 10.3, Proposition 29 (`\label{prop: z adic topology is hausdorff}`):
  `iInf_zSubmodule_eq_bot`, `t2Space_zAdicTopology`, `zAdicTopology_tendsto_unique`,
  `zAdicTopology_hasSum_unique`.
* Section 10.3, specialization of Lemmas 19–20 to `ℤ[[Q]] ⊆ ℤ[[Q]]{Γ}`:
  `continuous_mul_left_of_mem_coneSeries`, `hasSum_mul_left_of_mem_coneSeries`,
  `hasSum_mul_right_of_mem_coneSeries`.
* Section 10.3, Lemma 23 (`\label{lem: sum of linear terms}`):
  `hasSum_tPow_of_isBDFFamily`, `tsum_tPow_of_isBDFFamily`, `hasSum_monomial_coeff`.
-/

public section

namespace Papers.arxiv_2304_06932

section ConeIntervalsAndModule
variable {Γ : Type*} [AddCommGroup Γ]

/-- The subring inclusion `(ConeSeries Q).subtype : ConeSeries Q →+* BDFSeries Q` is injective. -/
theorem coneSeriesSubtype_injective (Q : AddSubmonoid Γ) :
    Function.Injective (ConeSeries Q).subtype :=
  (ConeSeries Q).subtype_injective

/-- Scalar multiplication of `b : ConeSeries Q` on `a : BDFSeries Q` is ring multiplication
`(b : BDFSeries Q) * a`. -/
theorem coneSeries_smul_eq_mul {Q : AddSubmonoid Γ} (b : ConeSeries Q) (a : BDFSeries Q) :
    b • a = (b : BDFSeries Q) * a := by rfl

/-- Evaluating `(b : ConeSeries Q) • (a : BDFSeries Q)` at `g : Γ` agrees with evaluating the
product `(b : BDFSeries Q) * a` at `g`. -/
@[simp] theorem coneSeries_smul_apply {Q : AddSubmonoid Γ} (b : ConeSeries Q) (a : BDFSeries Q)
    (g : Γ) : (b • a) g = ((b : BDFSeries Q) * a) g := by rfl

/-- The algebra structure map `algebraMap (ConeSeries Q) (BDFSeries Q)` is subtype coercion. -/
theorem algebraMap_coneSeries_apply {Q : AddSubmonoid Γ} (b : ConeSeries Q) :
    algebraMap (ConeSeries Q) (BDFSeries Q) b = (b : BDFSeries Q) := by rfl

/-- The cone downward interval `(-∞, g] := {h : Γ | coneLE Q h g}` below `g : Γ`. -/
def coneIic (Q : AddSubmonoid Γ) (g : Γ) : Set Γ := {h : Γ | coneLE Q h g}
theorem coneIic_def (Q : AddSubmonoid Γ) (g : Γ) : coneIic Q g = {h : Γ | coneLE Q h g} := by rfl
@[simp] theorem mem_coneIic_iff {Q : AddSubmonoid Γ} {g h : Γ} :
    h ∈ coneIic Q g ↔ coneLE Q h g := Iff.rfl

/-- Every element `g : Γ` belongs to its own cone downward interval `coneIic Q g`. -/
theorem self_mem_coneIic (Q : AddSubmonoid Γ) (g : Γ) : g ∈ coneIic Q g := coneLE_refl Q g

/-- Cone downward intervals are monotone in their upper endpoint with respect to `coneLE Q`. -/
theorem coneIic_mono {Q : AddSubmonoid Γ} {g₁ g₂ : Γ} (h : coneLE Q g₁ g₂) :
    coneIic Q g₁ ⊆ coneIic Q g₂ :=
  fun _ hx ↦ coneLE_trans Q hx h

/-- The cone downward set `(-∞, U] := {h : Γ | ∃ u ∈ U, coneLE Q h u}` generated by `U : Set Γ`. -/
def coneIicSet (Q : AddSubmonoid Γ) (U : Set Γ) : Set Γ := {h : Γ | ∃ u ∈ U, coneLE Q h u}
theorem coneIicSet_def (Q : AddSubmonoid Γ) (U : Set Γ) :
    coneIicSet Q U = {h : Γ | ∃ u ∈ U, coneLE Q h u} := by rfl
@[simp] theorem mem_coneIicSet_iff {Q : AddSubmonoid Γ} {U : Set Γ} {h : Γ} :
    h ∈ coneIicSet Q U ↔ ∃ u ∈ U, coneLE Q h u := Iff.rfl

@[simp] theorem coneIicSet_empty (Q : AddSubmonoid Γ) : coneIicSet Q (∅ : Set Γ) = ∅ := by
  ext; simp

@[simp] theorem coneIicSet_singleton (Q : AddSubmonoid Γ) (g : Γ) :
    coneIicSet Q ({g} : Set Γ) = coneIic Q g := by ext; simp

/-- `(-∞, U]` is the indexed union `⋃ u ∈ U, (-∞, u]` of singleton cone downward intervals. -/
theorem coneIicSet_eq_biUnion (Q : AddSubmonoid Γ) (U : Set Γ) :
    coneIicSet Q U = ⋃ u ∈ U, coneIic Q u := by ext; simp

/-- Every subset `U ⊆ Γ` is contained in its cone downward closure `coneIicSet Q U`. -/
theorem subset_coneIicSet (Q : AddSubmonoid Γ) (U : Set Γ) : U ⊆ coneIicSet Q U :=
  fun u hu ↦ ⟨u, hu, coneLE_refl Q u⟩

/-- If every element of `U` lies `coneLE Q`-below some element of `U'`, then
`coneIicSet Q U ⊆ coneIicSet Q U'`. -/
theorem coneIicSet_mono_of_forall_exists {Q : AddSubmonoid Γ} {U U' : Set Γ}
    (h : ∀ u ∈ U, ∃ u' ∈ U', coneLE Q u u') : coneIicSet Q U ⊆ coneIicSet Q U' := by
  rintro g ⟨u, hu, hgu⟩
  obtain ⟨u', hu', huu'⟩ := h u hu
  exact ⟨u', hu', coneLE_trans Q hgu huu'⟩

end ConeIntervalsAndModule

/-! ## Submodules `Z_g` and `Z_U` -/

section ZSubmodules
variable {Γ : Type*} [AddCommGroup Γ]

/-- Multiplying a series `a` supported away from `(-∞, g]` by any `b ∈ ConeSeries Q` yields zero at
every degree `u ≤_Q g`. -/
theorem mul_apply_eq_zero_of_disjoint_coneIic {Q : AddSubmonoid Γ} {a b : BDFSeries Q} {g : Γ}
    (hb : b ∈ ConeSeries Q) (ha : Disjoint a.support (coneIic Q g)) {u : Γ} (hu : coneLE Q u g) :
    (b * a) u = 0 := by
  rw [BDFSeries.mul_apply]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  obtain ⟨hbp, hap, hp_sum⟩ := BDFSeries.mem_mulSupportFinset_iff.mp hp
  have hp1Q : p.1 ∈ Q := mem_coneSeries_iff.mp hb hbp
  have hp2u : coneLE Q p.2 u := coneLE_iff.mpr ⟨p.1, hp1Q, by rw [add_comm]; exact hp_sum⟩
  have hp2g : coneLE Q p.2 g := coneLE_trans Q hp2u hu
  exact False.elim (Set.disjoint_left.mp ha (BDFSeries.mem_support_iff.mpr hap) hp2g)

/-- For `g : Γ`, the `ConeSeries Q`-submodule `Z_g` of `BDFSeries Q` consisting of series whose
support is disjoint from `(-∞, g]`. -/
noncomputable def zSubmoduleSingle (Q : AddSubmonoid Γ) (g : Γ) :
    Submodule (ConeSeries Q) (BDFSeries Q) where
  carrier := {a : BDFSeries Q | Disjoint a.support (coneIic Q g)}
  zero_mem' := by simp
  add_mem' {a₁ a₂} h₁ h₂ :=
    Set.disjoint_left.mpr fun u hu hug ↦ by
      have ha₁ : a₁ u = 0 := by
        by_contra hne; exact Set.disjoint_left.mp h₁ (BDFSeries.mem_support_iff.mpr hne) hug
      have ha₂ : a₂ u = 0 := by
        by_contra hne; exact Set.disjoint_left.mp h₂ (BDFSeries.mem_support_iff.mpr hne) hug
      exact BDFSeries.mem_support_iff.mp hu (by simp [ha₁, ha₂])
  smul_mem' b a ha :=
    Set.disjoint_left.mpr fun u hu hug ↦
      BDFSeries.mem_support_iff.mp hu (mul_apply_eq_zero_of_disjoint_coneIic b.2 ha hug)

theorem zSubmoduleSingle_def (Q : AddSubmonoid Γ) (g : Γ) :
    (zSubmoduleSingle Q g : Set (BDFSeries Q)) =
      {a : BDFSeries Q | Disjoint a.support (coneIic Q g)} := by rfl
theorem mem_zSubmoduleSingle_iff_disjoint {Q : AddSubmonoid Γ} {g : Γ} {a : BDFSeries Q} :
    a ∈ zSubmoduleSingle Q g ↔ Disjoint a.support (coneIic Q g) := Iff.rfl

@[simp] theorem mem_zSubmoduleSingle_iff {Q : AddSubmonoid Γ} {g : Γ} {a : BDFSeries Q} :
    a ∈ zSubmoduleSingle Q g ↔ ∀ h : Γ, coneLE Q h g → a h = 0 := by
  rw [mem_zSubmoduleSingle_iff_disjoint, Set.disjoint_left]
  refine forall_congr' fun h ↦ ?_
  rw [BDFSeries.mem_support_iff, mem_coneIic_iff]
  exact ⟨fun H hle ↦ Classical.not_not.mp fun hne ↦ H hne hle, fun H hne hle ↦ hne (H hle)⟩

/-- If `g₁ ≤_Q g₂`, then `Z_{g₂} ≤ Z_{g₁}`. -/
theorem zSubmoduleSingle_antitone {Q : AddSubmonoid Γ} {g₁ g₂ : Γ} (h : coneLE Q g₁ g₂) :
    zSubmoduleSingle Q g₂ ≤ zSubmoduleSingle Q g₁ :=
  fun _ ha ↦ Disjoint.mono_right (coneIic_mono h) ha

/-- For an arbitrary subset `S ⊆ Γ`, the `ConeSeries Q`-submodule `Z_S` of `BDFSeries Q` consisting
of series whose support is disjoint from `(-∞, S]`. -/
noncomputable def zSubmoduleSet (Q : AddSubmonoid Γ) (S : Set Γ) :
    Submodule (ConeSeries Q) (BDFSeries Q) where
  carrier := {a : BDFSeries Q | Disjoint a.support (coneIicSet Q S)}
  zero_mem' := by simp
  add_mem' {a₁ a₂} h₁ h₂ :=
    Set.disjoint_left.mpr fun g hg hgS ↦ by
      have ha₁ : a₁ g = 0 := by
        by_contra hne; exact Set.disjoint_left.mp h₁ (BDFSeries.mem_support_iff.mpr hne) hgS
      have ha₂ : a₂ g = 0 := by
        by_contra hne; exact Set.disjoint_left.mp h₂ (BDFSeries.mem_support_iff.mpr hne) hgS
      exact BDFSeries.mem_support_iff.mp hg (by simp [ha₁, ha₂])
  smul_mem' b a ha :=
    Set.disjoint_left.mpr fun g hg ⟨u, huS, hgu⟩ ↦ by
      have hau : Disjoint a.support (coneIic Q u) :=
        Disjoint.mono_right (fun _ hx ↦ mem_coneIicSet_iff.mpr ⟨u, huS, mem_coneIic_iff.mp hx⟩) ha
      exact BDFSeries.mem_support_iff.mp hg (mul_apply_eq_zero_of_disjoint_coneIic b.2 hau hgu)

theorem zSubmoduleSet_def (Q : AddSubmonoid Γ) (S : Set Γ) :
    (zSubmoduleSet Q S : Set (BDFSeries Q)) =
      {a : BDFSeries Q | Disjoint a.support (coneIicSet Q S)} := by rfl
theorem mem_zSubmoduleSet_iff_disjoint {Q : AddSubmonoid Γ} {S : Set Γ} {a : BDFSeries Q} :
    a ∈ zSubmoduleSet Q S ↔ Disjoint a.support (coneIicSet Q S) := Iff.rfl

@[simp] theorem mem_zSubmoduleSet_iff {Q : AddSubmonoid Γ} {S : Set Γ} {a : BDFSeries Q} :
    a ∈ zSubmoduleSet Q S ↔ ∀ g : Γ, (∃ u ∈ S, coneLE Q g u) → a g = 0 := by
  rw [mem_zSubmoduleSet_iff_disjoint, Set.disjoint_left]
  refine forall_congr' fun g ↦ ?_
  rw [BDFSeries.mem_support_iff, mem_coneIicSet_iff]
  exact ⟨fun H hle ↦ Classical.not_not.mp fun hne ↦ H hne hle, fun H hne hle ↦ hne (H hle)⟩

/-- For any subset `S ⊆ Γ`, `Z_S = ⋂_{u ∈ S} Z_u`. -/
theorem zSubmoduleSet_eq_iInf (Q : AddSubmonoid Γ) (S : Set Γ) :
    zSubmoduleSet Q S = ⨅ u ∈ S, zSubmoduleSingle Q u := by
  ext a; simp only [mem_zSubmoduleSet_iff, Submodule.mem_iInf, mem_zSubmoduleSingle_iff]
  exact ⟨fun H u hu g hgu ↦ H g ⟨u, hu, hgu⟩, fun H g ⟨u, hu, hgu⟩ ↦ H u hu g hgu⟩

/-- Type wrapper around `Finset Γ` equipping finite subsets of `Γ` with the directed cone
preorder `U ≤ U' ↔ ∀ u ∈ U, ∃ u' ∈ U', u ≤_Q u'` (`𝒫_fin(Γ)`). -/
@[ext]
structure FinsetConeDir (Q : AddSubmonoid Γ) where
  /-- Wrap a finite subset `U : Finset Γ` into `FinsetConeDir Q`. -/
  of ::
  /-- Underlying finite subset of `Γ`. -/
  val : Finset Γ

@[simp] theorem FinsetConeDir.of_val {Q : AddSubmonoid Γ} (U : FinsetConeDir Q) :
    FinsetConeDir.of (Q := Q) U.val = U := by rfl

/-- Cone domination preorder on `FinsetConeDir Q`: `U ≤ U'` iff every `u ∈ U.val` lies `coneLE Q`
below some `u' ∈ U'.val`. -/
instance instPreorderFinsetConeDir (Q : AddSubmonoid Γ) : Preorder (FinsetConeDir Q) where
  le U U' := ∀ u ∈ U.val, ∃ u' ∈ U'.val, coneLE Q u u'
  le_refl U u hu := ⟨u, hu, coneLE_refl Q u⟩
  le_trans U₁ U₂ U₃ h₁₂ h₂₃ u₁ hu₁ := by
    obtain ⟨u₂, hu₂, hle₁₂⟩ := h₁₂ u₁ hu₁
    obtain ⟨u₃, hu₃, hle₂₃⟩ := h₂₃ u₂ hu₂
    exact ⟨u₃, hu₃, coneLE_trans Q hle₁₂ hle₂₃⟩

@[simp] theorem FinsetConeDir.le_iff {Q : AddSubmonoid Γ} {U U' : FinsetConeDir Q} :
    U ≤ U' ↔ ∀ u ∈ U.val, ∃ u' ∈ U'.val, coneLE Q u u' := Iff.rfl

/-- Set inclusion `U ⊆ U'` of finite subsets implies `U ≤ U'` in `FinsetConeDir Q`. -/
theorem FinsetConeDir.of_le_of_subset {Q : AddSubmonoid Γ} {U U' : Finset Γ} (h : U ⊆ U') :
    FinsetConeDir.of (Q := Q) U ≤ FinsetConeDir.of (Q := Q) U' :=
  fun u hu ↦ ⟨u, h hu, coneLE_refl Q u⟩

/-- The empty subset `∅` witnesses that `FinsetConeDir Q` is inhabited (and hence nonempty). -/
instance instInhabitedFinsetConeDir (Q : AddSubmonoid Γ) : Inhabited (FinsetConeDir Q) := ⟨⟨∅⟩⟩

/-- `FinsetConeDir Q` is upward directed under `≤`, with `U.val ∪ U'.val` bounding `U` and `U'`. -/
instance instIsDirectedFinsetConeDir (Q : AddSubmonoid Γ) :
    IsDirected (FinsetConeDir Q) (· ≤ ·) where
  directed U U' := by
    classical
    exact ⟨⟨U.val ∪ U'.val⟩,
      fun u hu ↦ ⟨u, Finset.mem_union_left U'.val hu, coneLE_refl Q u⟩,
      fun u' hu' ↦ ⟨u', Finset.mem_union_right U.val hu', coneLE_refl Q u'⟩⟩

/-- For `U : FinsetConeDir Q`, the `ConeSeries Q`-submodule `Z_U` of `BDFSeries Q` consisting of
series whose support is disjoint from `(-∞, U]`. -/
noncomputable def zSubmodule (Q : AddSubmonoid Γ) (U : FinsetConeDir Q) :
    Submodule (ConeSeries Q) (BDFSeries Q) where
  carrier := {a : BDFSeries Q | Disjoint a.support (coneIicSet Q (U.val : Set Γ))}
  zero_mem' := (zSubmoduleSet Q (U.val : Set Γ)).zero_mem
  add_mem' h₁ h₂ := (zSubmoduleSet Q (U.val : Set Γ)).add_mem h₁ h₂
  smul_mem' b _ ha := (zSubmoduleSet Q (U.val : Set Γ)).smul_mem b ha

theorem zSubmodule_def (Q : AddSubmonoid Γ) (U : FinsetConeDir Q) :
    (zSubmodule Q U : Set (BDFSeries Q)) =
      {a : BDFSeries Q | Disjoint a.support (coneIicSet Q (U.val : Set Γ))} := by rfl
theorem zSubmodule_eq_zSubmoduleSet (Q : AddSubmonoid Γ) (U : FinsetConeDir Q) :
    zSubmodule Q U = zSubmoduleSet Q (U.val : Set Γ) := by rfl
theorem mem_zSubmodule_iff_disjoint {Q : AddSubmonoid Γ} {U : FinsetConeDir Q} {a : BDFSeries Q} :
    a ∈ zSubmodule Q U ↔ Disjoint a.support (coneIicSet Q (U.val : Set Γ)) := Iff.rfl

@[simp] theorem mem_zSubmodule_iff {Q : AddSubmonoid Γ} {U : FinsetConeDir Q} {a : BDFSeries Q} :
    a ∈ zSubmodule Q U ↔ ∀ g : Γ, (∃ u ∈ U.val, coneLE Q g u) → a g = 0 := by
  rw [zSubmodule_eq_zSubmoduleSet]
  simpa only [Finset.mem_coe] using (mem_zSubmoduleSet_iff (Q := Q) (S := (U.val : Set Γ)) (a := a))

/-- Two series differ by an element of `zSubmodule Q U` if and only if they have equal coefficients
at every degree in `(-∞, U]`. -/
theorem sub_mem_zSubmodule_iff {Q : AddSubmonoid Γ} {U : FinsetConeDir Q} {a b : BDFSeries Q} :
    a - b ∈ zSubmodule Q U ↔ ∀ g : Γ, (∃ u ∈ U.val, coneLE Q g u) → a g = b g := by
  rw [mem_zSubmodule_iff]; refine forall₂_congr fun g _ ↦ ?_
  rw [BDFSeries.sub_apply, sub_eq_zero]

/-- For every `U : FinsetConeDir Q`, `Z_U = ⨅ u ∈ U.val, Z_u`. -/
theorem zSubmodule_eq_iInf (Q : AddSubmonoid Γ) (U : FinsetConeDir Q) :
    zSubmodule Q U = ⨅ u ∈ U.val, zSubmoduleSingle Q u := by
  ext a; simp only [mem_zSubmodule_iff, Submodule.mem_iInf, mem_zSubmoduleSingle_iff]
  exact ⟨fun H u hu g hgu ↦ H g ⟨u, hu, hgu⟩, fun H g ⟨u, hu, hgu⟩ ↦ H u hu g hgu⟩

@[simp] theorem zSubmodule_empty (Q : AddSubmonoid Γ) : zSubmodule Q ⟨∅⟩ = ⊤ := by ext a; simp

@[simp] theorem zSubmodule_singleton (Q : AddSubmonoid Γ) (g : Γ) :
    zSubmodule Q ⟨{g}⟩ = zSubmoduleSingle Q g := by ext a; simp

/-- The assignment `U ↦ zSubmodule Q U` is order-reversing (`Antitone`) on `FinsetConeDir Q`. -/
theorem zSubmodule_antitone (Q : AddSubmonoid Γ) : Antitone (zSubmodule Q) := by
  intro U U' hUU' a ha
  rw [mem_zSubmodule_iff_disjoint] at ha ⊢
  refine Disjoint.mono_right (coneIicSet_mono_of_forall_exists ?_) ha
  intro u hu
  obtain ⟨u', hu', hle⟩ := hUU' u (Finset.mem_coe.mp hu)
  exact ⟨u', Finset.mem_coe.mpr hu', hle⟩

end ZSubmodules

/-! ## The `Z`-Adic Filtration, Topology, and Hausdorffness -/

section ZAdicFiltrationAndHausdorff
variable {Γ : Type*} [AddCommGroup Γ]

/-- The `Z`-adic directed filtration `U ↦ Z_U` of `BDFSeries Q` as a `ConeSeries Q`-module indexed
by `FinsetConeDir Q`. -/
noncomputable def zAdicFiltration (Q : AddSubmonoid Γ) :
    DirectedFiltration (ConeSeries Q) (BDFSeries Q) (FinsetConeDir Q) where
  nonempty := inferInstance
  directed := inferInstance
  submod := zSubmodule Q
  antitone := zSubmodule_antitone Q

theorem zAdicFiltration_submod (Q : AddSubmonoid Γ) :
    (zAdicFiltration Q).submod = zSubmodule Q := by rfl
@[simp] theorem zAdicFiltration_apply (Q : AddSubmonoid Γ) (U : FinsetConeDir Q) :
    zAdicFiltration Q U = zSubmodule Q U := by rfl
theorem mem_zAdicFiltration_submod_iff {Q : AddSubmonoid Γ} {U : FinsetConeDir Q}
    {a : BDFSeries Q} : a ∈ (zAdicFiltration Q).submod U ↔ a ∈ zSubmodule Q U := Iff.rfl

/-- The `Z`-adic linear topology on `BDFSeries Q` induced by `zAdicFiltration Q`. -/
@[instance_reducible]
noncomputable def zAdicTopology (Q : AddSubmonoid Γ) : TopologicalSpace (BDFSeries Q) :=
  (zAdicFiltration Q).adicTopology
theorem zAdicTopology_def (Q : AddSubmonoid Γ) :
    zAdicTopology Q = (zAdicFiltration Q).adicTopology := by rfl

/-- Equipped with `zAdicTopology Q`, `BDFSeries Q` is a linear topological `ConeSeries Q`-module. -/
theorem isLinearTopologicalModule_zAdicTopology (Q : AddSubmonoid Γ) :
    @IsLinearTopologicalModule (ConeSeries Q) _ (BDFSeries Q) _ _ (zAdicTopology Q) :=
  (zAdicFiltration Q).isLinearTopologicalModule

/-- Equipped with `zAdicTopology Q`, `BDFSeries Q` is a topological additive group. -/
theorem isTopologicalAddGroup_zAdicTopology (Q : AddSubmonoid Γ) :
    @IsTopologicalAddGroup (BDFSeries Q) (zAdicTopology Q) _ :=
  isTopologicalAddGroup_adicTopology (zAdicFiltration Q)

/-- Scalar multiplication `ConeSeries Q × BDFSeries Q → BDFSeries Q` is continuous with respect to
the discrete topology on `ConeSeries Q` and `zAdicTopology Q` on `BDFSeries Q`. -/
theorem continuousSMul_zAdicTopology (Q : AddSubmonoid Γ) :
    @ContinuousSMul (ConeSeries Q) (BDFSeries Q) _
      (⊥ : TopologicalSpace (ConeSeries Q)) (zAdicTopology Q) :=
  continuousSMul_adicTopology (zAdicFiltration Q)

/-- Neighborhood characterization in `zAdicTopology Q`: `s` is a neighborhood of `a` iff some coset
`a + Z_U` (`U : Finset Γ`) is contained in `s`. -/
theorem mem_nhds_zAdicTopology_iff {Q : AddSubmonoid Γ} {a : BDFSeries Q} {s : Set (BDFSeries Q)} :
    s ∈ @nhds (BDFSeries Q) (zAdicTopology Q) a ↔
      ∃ U : Finset Γ, ∀ b : BDFSeries Q,
        (∀ g : Γ, (∃ u ∈ U, coneLE Q g u) → b g = a g) → b ∈ s := by
  rw [zAdicTopology_def, mem_nhds_adicTopology_iff]
  exact ⟨fun ⟨U, hU⟩ ↦ ⟨U.val, fun b hb ↦ hU b ((sub_mem_zSubmodule_iff (U := U)).mpr hb)⟩,
    fun ⟨U, hU⟩ ↦ ⟨⟨U⟩, fun b hb ↦ hU b ((sub_mem_zSubmodule_iff (U := ⟨U⟩)).mp hb)⟩⟩

/-- Net convergence characterization in `zAdicTopology Q`. -/
theorem tendsto_zAdicTopology_iff {Q : AddSubmonoid Γ} {I : Type*} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] {x : I → BDFSeries Q} {a : BDFSeries Q} :
    Filter.Tendsto x Filter.atTop (@nhds (BDFSeries Q) (zAdicTopology Q) a) ↔
      ∀ U : Finset Γ, ∃ i : I, ∀ j : I, i ≤ j →
        ∀ g : Γ, (∃ u ∈ U, coneLE Q g u) → x j g = a g := by
  rw [zAdicTopology_def, tendsto_adicTopology_iff]
  refine ⟨fun H U ↦ ?_, fun H U ↦ ?_⟩
  · obtain ⟨i, hi⟩ := H ⟨U⟩
    exact ⟨i, fun j hij ↦ (sub_mem_zSubmodule_iff (U := ⟨U⟩)).mp (hi j hij)⟩
  · obtain ⟨i, hi⟩ := H U.val
    exact ⟨i, fun j hij ↦ (sub_mem_zSubmodule_iff (U := U)).mpr (hi j hij)⟩

/-- The intersection `⨅ U, Z_U` over all finite subsets `U` of `Γ` is trivial (`⊥`). -/
theorem iInf_zSubmodule_eq_bot (Q : AddSubmonoid Γ) :
    (⨅ U : FinsetConeDir Q, zSubmodule Q U) = ⊥ := by
  rw [eq_bot_iff]; intro f hf
  rw [Submodule.mem_iInf] at hf; rw [Submodule.mem_bot]; ext g
  have hfg := hf ⟨{g}⟩
  rw [zSubmodule_singleton, mem_zSubmoduleSingle_iff] at hfg
  exact hfg g (coneLE_refl Q g)

/-- The `Z`-adic topology on `BDFSeries Q` is Hausdorff (`T2Space`). -/
theorem t2Space_zAdicTopology (Q : AddSubmonoid Γ) :
    @T2Space (BDFSeries Q) (zAdicTopology Q) :=
  (t2Space_adicTopology_iff_iInf_eq_bot (zAdicFiltration Q)).mpr (iInf_zSubmodule_eq_bot Q)

/-- Any net indexed by a nonempty directed preorder in `BDFSeries Q` converges to at most one point
with respect to `zAdicTopology Q`. -/
theorem zAdicTopology_tendsto_unique {Q : AddSubmonoid Γ} {I : Type*} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] {x : I → BDFSeries Q} {a b : BDFSeries Q}
    (ha : Filter.Tendsto x Filter.atTop (@nhds (BDFSeries Q) (zAdicTopology Q) a))
    (hb : Filter.Tendsto x Filter.atTop (@nhds (BDFSeries Q) (zAdicTopology Q) b)) : a = b :=
  (zAdicFiltration Q).tendsto_unique (iInf_zSubmodule_eq_bot Q) ha hb

/-- Any unconditional series in `BDFSeries Q` converges to at most one sum with respect to
`zAdicTopology Q`. -/
theorem zAdicTopology_hasSum_unique {Q : AddSubmonoid Γ} {A : Type*} {f : A → BDFSeries Q}
    {x y : BDFSeries Q}
    (hx : @HasSum (BDFSeries Q) A _ (zAdicTopology Q) f x (SummationFilter.unconditional A))
    (hy : @HasSum (BDFSeries Q) A _ (zAdicTopology Q) f y (SummationFilter.unconditional A)) :
    x = y :=
  (zAdicFiltration Q).hasSum_unique (iInf_zSubmodule_eq_bot Q) hx hy

end ZAdicFiltrationAndHausdorff

/-! ## Series Convergence Criteria and Generating Series of BDF Families -/

section SeriesConvergence
variable {Γ : Type*} [AddCommGroup Γ] {Q : AddSubmonoid Γ}

/-- Explicit characterization of unconditional series convergence in `zAdicTopology Q`:
`∑ a, f a` converges to `s` iff for every finite subset `U : Finset Γ` there exists `B : Finset A`
such that `(∑ c ∈ C, f c) g = s g` for all `C ⊇ B` and all `g ∈ (-∞, U]`. -/
theorem hasSum_zAdicTopology_iff {A : Type*} {f : A → BDFSeries Q} {s : BDFSeries Q} :
    @HasSum (BDFSeries Q) A _ (zAdicTopology Q) f s (SummationFilter.unconditional A) ↔
      ∀ U : Finset Γ, ∃ B : Finset A, ∀ C : Finset A, B ⊆ C →
        ∀ g : Γ, (∃ u ∈ U, coneLE Q g u) → (∑ c ∈ C, f c) g = s g := by
  rw [zAdicTopology_def, hasSum_adicTopology_iff]
  refine ⟨fun H U ↦ ?_, fun H U ↦ ?_⟩
  · obtain ⟨B, hB⟩ := H ⟨U⟩
    exact ⟨B, fun C hBC g hg ↦ ((sub_mem_zSubmodule_iff (U := ⟨U⟩)).mp (hB C hBC) g hg).symm⟩
  · obtain ⟨B, hB⟩ := H U.val
    exact ⟨B, fun C hBC ↦ (sub_mem_zSubmodule_iff (U := U)).mpr fun g hg ↦ (hB C hBC g hg).symm⟩

/-- Locally finite sufficient condition for unconditional series convergence in `zAdicTopology Q`:
if for every finite set `U : Finset Γ` only finitely many indices `a : A` have `f a` supported in
`(-∞, U]`, and `s g` agrees with every finite sum covering the nonzero terms at degree `g`, then
`∑ a, f a` converges to `s` in `zAdicTopology Q`. -/
theorem hasSum_zAdicTopology_of_locallyFinite {A : Type*} (f : A → BDFSeries Q) (s : BDFSeries Q)
    (hfin : ∀ U : Finset Γ, {a : A | ∃ g : Γ, (∃ u ∈ U, coneLE Q g u) ∧ f a g ≠ 0}.Finite)
    (heq : ∀ g : Γ, ∀ B : Finset A, (∀ a : A, f a g ≠ 0 → a ∈ B) → (∑ a ∈ B, f a g) = s g) :
    @HasSum (BDFSeries Q) A _ (zAdicTopology Q) f s (SummationFilter.unconditional A) := by
  rw [hasSum_zAdicTopology_iff]; intro U
  refine ⟨(hfin U).toFinset, fun C hBC g hg ↦ ?_⟩
  rw [BDFSeries.sum_apply]
  exact heq g C fun a hfa ↦ hBC ((hfin U).mem_toFinset.mpr ⟨g, hg, hfa⟩)

/-- Left scalar multiplication by any `r : ConeSeries Q` is continuous on `BDFSeries Q` in
`zAdicTopology Q`. -/
theorem continuous_smul_const_zAdicTopology (Q : AddSubmonoid Γ) (r : ConeSeries Q) :
    @Continuous (BDFSeries Q) (BDFSeries Q) (zAdicTopology Q) (zAdicTopology Q) (fun a ↦ r • a) :=
  continuous_smul_const_adicTopology (zAdicFiltration Q) r

/-- Left multiplication by any `b ∈ ConeSeries Q` is continuous on `BDFSeries Q` in
`zAdicTopology Q`. -/
theorem continuous_mul_left_of_mem_coneSeries {b : BDFSeries Q} (hb : b ∈ ConeSeries Q) :
    @Continuous (BDFSeries Q) (BDFSeries Q) (zAdicTopology Q) (zAdicTopology Q)
      (fun a ↦ b * a) :=
  continuous_smul_const_zAdicTopology Q ⟨b, hb⟩

/-- Right multiplication by any `b ∈ ConeSeries Q` is continuous on `BDFSeries Q` in
`zAdicTopology Q`. -/
theorem continuous_mul_right_of_mem_coneSeries {b : BDFSeries Q} (hb : b ∈ ConeSeries Q) :
    @Continuous (BDFSeries Q) (BDFSeries Q) (zAdicTopology Q) (zAdicTopology Q)
      (fun a ↦ a * b) := by
  simpa only [mul_comm] using continuous_mul_left_of_mem_coneSeries hb

/-- Scalar multiplication by `r : ConeSeries Q` preserves unconditional series convergence in
`zAdicTopology Q`. -/
theorem hasSum_smul_zAdicTopology (r : ConeSeries Q) {A : Type*} {f : A → BDFSeries Q}
    {s : BDFSeries Q}
    (hf : @HasSum (BDFSeries Q) A _ (zAdicTopology Q) f s (SummationFilter.unconditional A)) :
    @HasSum (BDFSeries Q) A _ (zAdicTopology Q) (fun a ↦ r • f a) (r • s)
      (SummationFilter.unconditional A) :=
  hasSum_smul_adicTopology (zAdicFiltration Q) r hf

/-- Left multiplication by any `b ∈ ConeSeries Q` preserves unconditional series convergence in
`zAdicTopology Q`. -/
theorem hasSum_mul_left_of_mem_coneSeries {b : BDFSeries Q} (hb : b ∈ ConeSeries Q) {A : Type*}
    {f : A → BDFSeries Q} {s : BDFSeries Q}
    (hf : @HasSum (BDFSeries Q) A _ (zAdicTopology Q) f s (SummationFilter.unconditional A)) :
    @HasSum (BDFSeries Q) A _ (zAdicTopology Q) (fun a ↦ b * f a) (b * s)
      (SummationFilter.unconditional A) :=
  hasSum_smul_zAdicTopology (⟨b, hb⟩ : ConeSeries Q) hf

/-- Right multiplication by any `b ∈ ConeSeries Q` preserves unconditional series convergence in
`zAdicTopology Q`. -/
theorem hasSum_mul_right_of_mem_coneSeries {b : BDFSeries Q} (hb : b ∈ ConeSeries Q) {A : Type*}
    {f : A → BDFSeries Q} {s : BDFSeries Q}
    (hf : @HasSum (BDFSeries Q) A _ (zAdicTopology Q) f s (SummationFilter.unconditional A)) :
    @HasSum (BDFSeries Q) A _ (zAdicTopology Q) (fun a ↦ f a * b) (s * b)
      (SummationFilter.unconditional A) := by
  simpa only [mul_comm] using hasSum_mul_left_of_mem_coneSeries hb hf

/-- Multiplication by any basis monomial `BDFSeries.tPow Q g` preserves unconditional series
convergence in `zAdicTopology Q`. -/
theorem hasSum_tPow_mul_zAdicTopology (g : Γ) {A : Type*} {f : A → BDFSeries Q} {s : BDFSeries Q}
    (hf : @HasSum (BDFSeries Q) A _ (zAdicTopology Q) f s (SummationFilter.unconditional A)) :
    @HasSum (BDFSeries Q) A _ (zAdicTopology Q) (fun a ↦ BDFSeries.tPow Q g * f a)
      (BDFSeries.tPow Q g * s) (SummationFilter.unconditional A) := by
  classical
  let φ : BDFSeries Q →+ BDFSeries Q :=
    { toFun := fun a ↦ BDFSeries.tPow Q g * a
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  refine hasSum_map_addMonoidHom_adicTopology (zAdicFiltration Q) (zAdicFiltration Q) φ ?_ hf
  intro U; refine ⟨⟨U.val.image (· - g)⟩, fun a ha ↦ ?_⟩
  rw [zAdicFiltration_submod, mem_zSubmodule_iff] at ha ⊢
  intro h ⟨u, huU, hhu⟩
  change (BDFSeries.tPow Q g * a) h = 0; rw [BDFSeries.tPow_mul_apply]
  refine ha (h - g) ⟨u - g, Finset.mem_image_of_mem _ huU, ?_⟩
  rw [coneLE_iff_sub_mem] at hhu ⊢
  have heq : u - g - (h - g) = u - h := by abel
  rwa [heq]

/-- Every series `a : BDFSeries Q` is the convergent unconditional sum in `zAdicTopology Q` of its
homogeneous monomial terms `g ↦ BDFSeries.monomial Q g (a g)`. -/
theorem hasSum_monomial_coeff (a : BDFSeries Q) :
    @HasSum (BDFSeries Q) Γ _ (zAdicTopology Q) (fun g ↦ BDFSeries.monomial Q g (a g)) a
      (SummationFilter.unconditional Γ) := by
  classical
  refine hasSum_zAdicTopology_of_locallyFinite _ a (fun U ↦ ?_) (fun h B hB ↦ ?_)
  · refine (U.finite_toSet.biUnion
      fun u _ ↦ isConeDownwardFinite_iff.mp a.isConeDownwardFinite u).subset ?_
    rintro g ⟨h, ⟨u, huU, hhu⟩, hne⟩
    have hhg : h = g := by
      by_contra hne_hg; exact hne (BDFSeries.monomial_apply_of_ne Q (a g) hne_hg)
    subst hhg
    have hag : a h ≠ 0 := fun ha0 ↦ hne (by simp [ha0])
    exact Set.mem_biUnion huU ⟨BDFSeries.mem_support_iff.mpr hag, hhu⟩
  · by_cases hah : a h = 0
    · refine (Finset.sum_eq_zero fun g _ ↦ ?_).trans hah.symm
      by_cases hhg : h = g
      · subst hhg; simp [hah]
      · exact BDFSeries.monomial_apply_of_ne Q (a g) hhg
    · have hhB : h ∈ B := hB h (by rwa [BDFSeries.monomial_apply_self])
      rw [Finset.sum_eq_single h]
      · exact BDFSeries.monomial_apply_self Q h (a h)
      · intro g _ hgh; exact BDFSeries.monomial_apply_of_ne Q (a g) hgh.symm
      · intro hh_not; exact False.elim (hh_not hhB)

/-- For any BDF family `g : I → Γ`, the unconditional monomial series `∑ i, t^(g i)` converges in
`zAdicTopology Q` to the generating series `BDFSeries.ofBDFFamily Q g hg`. -/
theorem hasSum_tPow_of_isBDFFamily {I : Type*} {g : I → Γ} (hg : IsBDFFamily Q g) :
    @HasSum (BDFSeries Q) I _ (zAdicTopology Q) (fun i ↦ BDFSeries.tPow Q (g i))
      (BDFSeries.ofBDFFamily Q g hg) (SummationFilter.unconditional I) := by
  classical
  refine hasSum_zAdicTopology_of_locallyFinite _ (BDFSeries.ofBDFFamily Q g hg)
    (fun U ↦ ?_) (fun h B hB ↦ ?_)
  · refine (hg.finite_exists_mem_coneLE U).subset ?_
    rintro i ⟨h, ⟨u, huU, hhu⟩, hne⟩
    have hhi : h = g i := by
      by_contra hne_hi; rw [BDFSeries.tPow_def] at hne
      exact hne (BDFSeries.monomial_apply_of_ne Q 1 hne_hi)
    subst hhi; exact ⟨u, huU, hhu⟩
  · rw [BDFSeries.ofBDFFamily_apply_eq_card_toFinset]
    have hsum : (∑ i ∈ B, BDFSeries.tPow Q (g i) h) = ((B.filter fun i ↦ g i = h).card : ℤ) := by
      simp_rw [BDFSeries.tPow_apply, eq_comm (a := h)]; rw [Finset.sum_boole]
    rw [hsum]; congr 2; ext i
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨fun hi ↦ hi.2, fun (hi : g i = h) ↦ ⟨hB i ?_, hi⟩⟩
    rw [hi, BDFSeries.tPow_def, BDFSeries.monomial_apply_self]; exact one_ne_zero

/-- Topological `tsum` form of `hasSum_tPow_of_isBDFFamily` in the Hausdorff space
`(BDFSeries Q, zAdicTopology Q)`. -/
theorem tsum_tPow_of_isBDFFamily {I : Type*} {g : I → Γ} (hg : IsBDFFamily Q g) :
    @tsum (BDFSeries Q) I _ (zAdicTopology Q) (fun i ↦ BDFSeries.tPow Q (g i))
      (SummationFilter.unconditional I) = BDFSeries.ofBDFFamily Q g hg := by
  let _ : TopologicalSpace (BDFSeries Q) := zAdicTopology Q
  have _ : T2Space (BDFSeries Q) := t2Space_zAdicTopology Q
  exact (hasSum_tPow_of_isBDFFamily hg).tsum_eq

end SeriesConvergence

end Papers.arxiv_2304_06932
