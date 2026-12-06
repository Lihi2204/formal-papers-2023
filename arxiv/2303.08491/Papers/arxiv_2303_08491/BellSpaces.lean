module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaas Pieter Hart, "Many subalgebras of
   $\mathcal{P}(\omega)/\mathit{fin}$", arXiv:2303.08491 (v4), https://arxiv.org/abs/2303.08491,
   DOI: https://doi.org/10.1016/j.topol.2025.109280. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.BooleanAlgebra.SigmaLinked
public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Bell Compactifications, $\sigma$-$n$-Linked Clopen Algebras, and Quotient Maps

Section 5 of Klaas Pieter Hart, *Many subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$*
(`arXiv:2303.08491v4`): `BellTailSum`, one-point compactifications `BellCompactSpace`,
`clopenSlice`, `isSigmaLinked_clopens_bellCompactSpace`, `isBooleanCCC_clopens_bellCompactSpace`,
`collapseToSummand` / `stoneToClopensBellCompact` non-embeddability, and `bellQuotientMap`.
-/

public section

namespace Papers.arxiv_2303_08491

open Filter Function Set TopologicalSpace Topology

universe u

/-! ### 1. Disjoint topological tail sum $\bigoplus_{k \ge n} \mathrm{Spec}_{\mathrm{B}}(B_k)$ -/

/-- Disjoint topological sum $\bigoplus_{k \ge n} \mathrm{Spec}_{\mathrm{B}}(B_k)$ for `k ≥ n`. -/
@[expose] def BellTailSum (B : ℕ → Type u) [∀ k, BooleanAlgebra (B k)] (n : ℕ) : Type u :=
  Σ k : {k : ℕ // n ≤ k}, StoneSpectrum (B k.1)

namespace BellTailSum

section
variable {B : ℕ → Type u} [∀ k, BooleanAlgebra (B k)] {n : ℕ}
/-- Summand index `k : {k : ℕ // n ≤ k}` of a point in `BellTailSum B n`. -/
@[expose] def fst (p : BellTailSum B n) : {k : ℕ // n ≤ k} := p.1
/-- Stone-space coordinate of a point `p : BellTailSum B n`. -/
@[expose] def snd (p : BellTailSum B n) : StoneSpectrum (B p.fst.1) := p.2
/-- Constructor for `BellTailSum B n` from index `k` and `x : StoneSpectrum (B k.1)`. -/
@[expose] def mk (k : {k : ℕ // n ≤ k}) (x : StoneSpectrum (B k.1)) : BellTailSum B n := ⟨k, x⟩

@[simp, grind =] theorem fst_mk (k : {k : ℕ // n ≤ k}) (x : StoneSpectrum (B k.1)) :
    (mk k x).fst = k := rfl
@[simp, grind =] theorem snd_mk (k : {k : ℕ // n ≤ k}) (x : StoneSpectrum (B k.1)) :
    (mk k x).snd = x := rfl
@[simp] theorem mk_fst_snd (p : BellTailSum B n) : mk p.fst p.snd = p := rfl
@[simp] theorem mk_inj_iff {k : {k : ℕ // n ≤ k}} {x y : StoneSpectrum (B k.1)} :
    mk (B := B) k x = mk (B := B) k y ↔ x = y :=
  ⟨fun h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2, fun h ↦ h ▸ rfl⟩
theorem fst_eq_of_mk_eq {k₁ k₂ : {k : ℕ // n ≤ k}} {x₁ : StoneSpectrum (B k₁.1)}
    {x₂ : StoneSpectrum (B k₂.1)} (h : mk (B := B) k₁ x₁ = mk (B := B) k₂ x₂) : k₁ = k₂ :=
  congrArg fst h
end

section
variable (B : ℕ → Type u) [∀ k, BooleanAlgebra (B k)] (n : ℕ)
instance instTopologicalSpace : TopologicalSpace (BellTailSum B n) :=
  inferInstanceAs (TopologicalSpace (Σ k : {k : ℕ // n ≤ k}, StoneSpectrum (B k.1)))
instance instT2Space : T2Space (BellTailSum B n) :=
  inferInstanceAs (T2Space (Σ k : {k : ℕ // n ≤ k}, StoneSpectrum (B k.1)))
instance instLocallyCompactSpace : LocallyCompactSpace (BellTailSum B n) where
  local_compact_nhds p U hU := by
    rcases p with ⟨k, u⟩
    let emb := @Sigma.mk {j : ℕ // n ≤ j} (fun j ↦ StoneSpectrum (B j.1)) k
    let p' : Σ j : {j : ℕ // n ≤ j}, StoneSpectrum (B j.1) := ⟨k, u⟩
    let U' : Set (Σ j : {j : ℕ // n ≤ j}, StoneSpectrum (B j.1)) := U
    have hnhds : 𝓝 p' = Filter.map emb (𝓝 u) :=
      Sigma.nhds_mk (σ := fun j : {j : ℕ // n ≤ j} ↦ StoneSpectrum (B j.1)) k u
    have hpre : emb ⁻¹' U' ∈ 𝓝 u := by
      have hU' : U' ∈ 𝓝 p' := hU; rwa [hnhds, Filter.mem_map] at hU'
    obtain ⟨V, ⟨hVcl, huV⟩, hVU⟩ :=
      (zeroDimensionalSpace_iff_nhds_hasBasis_isClopen.mp inferInstance u).mem_iff.mp hpre
    exact ⟨mk k '' V, hnhds ▸ Filter.image_mem_map (hVcl.isOpen.mem_nhds huV),
      Set.image_subset_iff.mpr hVU,
      hVcl.isClosed.isCompact.image (continuous_sigmaMk : Continuous emb)⟩
end

section
variable {B : ℕ → Type u} [∀ k, BooleanAlgebra (B k)] {n : ℕ}
theorem continuous_mk (k : {k : ℕ // n ≤ k}) : Continuous (mk (B := B) k) :=
  (continuous_sigmaMk : Continuous (@Sigma.mk {j : ℕ // n ≤ j} (fun j ↦ StoneSpectrum (B j.1)) k))
theorem continuous_of_forall {X : Type*} [TopologicalSpace X] {f : BellTailSum B n → X}
    (hf : ∀ k : {k : ℕ // n ≤ k}, Continuous fun x ↦ f (mk k x)) : Continuous f :=
  (continuous_sigma (fun k ↦ hf k) :
    Continuous (f : (Σ j : {j : ℕ // n ≤ j}, StoneSpectrum (B j.1)) → X))
theorem isOpenEmbedding_mk (k : {k : ℕ // n ≤ k}) : Topology.IsOpenEmbedding (mk (B := B) k) :=
  (Topology.IsOpenEmbedding.sigmaMk : Topology.IsOpenEmbedding
    (@Sigma.mk {j : ℕ // n ≤ j} (fun j ↦ StoneSpectrum (B j.1)) k))
theorem isClosedEmbedding_mk (k : {k : ℕ // n ≤ k}) :
    Topology.IsClosedEmbedding (mk (B := B) k) :=
  (Topology.IsClosedEmbedding.sigmaMk : Topology.IsClosedEmbedding
    (@Sigma.mk {j : ℕ // n ≤ j} (fun j ↦ StoneSpectrum (B j.1)) k))

/-- Every compact subset of `BellTailSum B n` is contained in a finite union of summands. -/
theorem exists_finset_subset_biUnion_range_mk_of_isCompact {K : Set (BellTailSum B n)}
    (hK : IsCompact K) :
    ∃ F : Finset {k : ℕ // n ≤ k}, K ⊆ ⋃ k ∈ F, Set.range (mk (B := B) k) :=
  hK.elim_finite_subcover (fun k : {k : ℕ // n ≤ k} ↦ Set.range (mk k))
    (fun k ↦ (isOpenEmbedding_mk k).isOpen_range) fun p _ ↦ Set.mem_iUnion.mpr ⟨p.fst, p.snd, rfl⟩

/-- Every compact subset of `BellTailSum B n` meets only finitely many summands. -/
theorem finite_summands_inter_of_isCompact {K : Set (BellTailSum B n)} (hK : IsCompact K) :
    {k : {k : ℕ // n ≤ k} | (K ∩ Set.range (mk (B := B) k)).Nonempty}.Finite := by
  obtain ⟨F, hKF⟩ := exists_finset_subset_biUnion_range_mk_of_isCompact hK
  refine F.finite_toSet.subset fun k ⟨p, hpK, _, hx⟩ ↦ ?_
  obtain ⟨_, hjF, _, hy⟩ := Set.mem_iUnion₂.mp (hKF hpK)
  exact (fst_eq_of_mk_eq (hx.symm ▸ hy)) ▸ hjF
end

end BellTailSum

/-! ### 2. One-point compactification `BellCompactSpace` and summand embeddings -/

/-- The one-point compactification $X_n = \mathrm{OnePoint}(\bigoplus_{k \ge n} S_k)$. -/
@[expose] def BellCompactSpace (B : ℕ → Type u) [∀ k, BooleanAlgebra (B k)] (n : ℕ) : Type u :=
  OnePoint (BellTailSum B n)
/-- The point at infinity $\infty_n$ of `BellCompactSpace B n`. -/
@[expose] def infty (B : ℕ → Type u) [∀ k, BooleanAlgebra (B k)] (n : ℕ) : BellCompactSpace B n :=
  (OnePoint.infty : OnePoint (BellTailSum B n))
/-- Canonical inclusion of the `k`-th Stone summand into `BellCompactSpace B n`. -/
@[expose] def coeSummand {B : ℕ → Type u} [∀ k, BooleanAlgebra (B k)] {n : ℕ}
    (k : {k : ℕ // n ≤ k}) (x : StoneSpectrum (B k.1)) : BellCompactSpace B n :=
  ((BellTailSum.mk k x : BellTailSum B n) : OnePoint (BellTailSum B n))

section
variable (B : ℕ → Type u) [∀ k, BooleanAlgebra (B k)] (n : ℕ)
instance instTopologicalSpaceBellCompactSpace : TopologicalSpace (BellCompactSpace B n) :=
  inferInstanceAs (TopologicalSpace (OnePoint (BellTailSum B n)))
instance instCompactSpaceBellCompactSpace : CompactSpace (BellCompactSpace B n) :=
  inferInstanceAs (CompactSpace (OnePoint (BellTailSum B n)))
instance instT2SpaceBellCompactSpace : T2Space (BellCompactSpace B n) :=
  inferInstanceAs (T2Space (OnePoint (BellTailSum B n)))
end

section
variable {B : ℕ → Type u} [∀ k, BooleanAlgebra (B k)] {n : ℕ}
theorem eq_infty_or_exists_coeSummand (z : BellCompactSpace B n) :
    z = infty B n ∨ ∃ (k : {k : ℕ // n ≤ k}) (x : StoneSpectrum (B k.1)), z = coeSummand k x := by
  induction z using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe p => exact Or.inr ⟨p.fst, p.snd, rfl⟩
@[simp] theorem coeSummand_ne_infty (k : {k : ℕ // n ≤ k}) (x : StoneSpectrum (B k.1)) :
    coeSummand k x ≠ infty B n := OnePoint.coe_ne_infty _
@[simp] theorem coeSummand_inj_iff {k : {k : ℕ // n ≤ k}} {x y : StoneSpectrum (B k.1)} :
    coeSummand k x = coeSummand k y ↔ x = y :=
  ⟨fun h ↦ BellTailSum.mk_inj_iff.mp (OnePoint.coe_injective h), fun h ↦ h ▸ rfl⟩
theorem coeSummand_ne_of_ne {k₁ k₂ : {k : ℕ // n ≤ k}} (hk : k₁ ≠ k₂)
    (x₁ : StoneSpectrum (B k₁.1)) (x₂ : StoneSpectrum (B k₂.1)) :
    coeSummand k₁ x₁ ≠ coeSummand k₂ x₂ := fun h ↦
  hk (BellTailSum.fst_eq_of_mk_eq (OnePoint.coe_injective h))
private lemma continuous_coeSummand (k : {k : ℕ // n ≤ k}) :
    Continuous (coeSummand (B := B) k) :=
  (OnePoint.continuous_coe.comp (BellTailSum.continuous_mk k) :
    @Continuous _ (OnePoint (BellTailSum B n)) _ OnePoint.instTopologicalSpace _)

variable (B) in
/-- Continuous embedding of `StoneSpectrum (B k.1)` into `BellCompactSpace B n`. -/
def summandEmb (k : {k : ℕ // n ≤ k}) : C(StoneSpectrum (B k.1), BellCompactSpace B n) where
  toFun := coeSummand k
  continuous_toFun := continuous_coeSummand k
@[simp, grind =] theorem summandEmb_apply (B : ℕ → Type u) [∀ k, BooleanAlgebra (B k)] {n : ℕ}
    (k : {k : ℕ // n ≤ k}) (x : StoneSpectrum (B k.1)) :
    summandEmb B k x = coeSummand k x := by rfl
variable (B) in
theorem summandEmb_injective (k : {k : ℕ // n ≤ k}) : Function.Injective (summandEmb B k) :=
  fun _ _ h ↦ coeSummand_inj_iff.mp (by simpa [summandEmb_apply] using h)
variable (B) in
theorem isOpenEmbedding_summandEmb (k : {k : ℕ // n ≤ k}) :
    Topology.IsOpenEmbedding (summandEmb B k) :=
  (OnePoint.isOpenEmbedding_coe.comp (BellTailSum.isOpenEmbedding_mk k) :
    @Topology.IsOpenEmbedding _ (OnePoint (BellTailSum B n)) _ OnePoint.instTopologicalSpace _)
variable (B) in
theorem isClosedEmbedding_summandEmb (k : {k : ℕ // n ≤ k}) :
    Topology.IsClosedEmbedding (summandEmb B k) :=
  (summandEmb B k).continuous.isClosedEmbedding (summandEmb_injective B k)
variable (B) in
theorem isClopen_range_summandEmb (k : {k : ℕ // n ≤ k}) :
    IsClopen (Set.range (summandEmb B k)) :=
  ⟨(isClosedEmbedding_summandEmb B k).isClosed_range,
    (isOpenEmbedding_summandEmb B k).isOpen_range⟩
end

section
variable (B : ℕ → Type u) [∀ k, BooleanAlgebra (B k)] (n : ℕ)
private theorem totallySeparatedSpace_bellCompactSpace :
    TotallySeparatedSpace (BellCompactSpace B n) := by
  rw [totallySeparatedSpace_iff_exists_isClopen]; intro x y hxy
  rcases eq_infty_or_exists_coeSummand x with rfl | ⟨k₁, u, rfl⟩ <;>
    rcases eq_infty_or_exists_coeSummand y with rfl | ⟨k₂, v, rfl⟩
  · exact absurd rfl hxy
  · exact ⟨(Set.range (summandEmb B k₂))ᶜ, (isClopen_range_summandEmb B k₂).compl,
      fun ⟨_, hx⟩ ↦ coeSummand_ne_infty k₂ _ hx, by simp⟩
  · exact ⟨Set.range (summandEmb B k₁), isClopen_range_summandEmb B k₁, ⟨u, rfl⟩,
      fun ⟨_, hy⟩ ↦ coeSummand_ne_infty k₁ _ hy⟩
  · by_cases hk : k₁ = k₂
    · subst hk
      obtain ⟨W, hWcl, huW, hvW⟩ := exists_isClopen_of_totally_separated
        (α := StoneSpectrum (B k₁.1)) (fun h ↦ hxy (coeSummand_inj_iff.mpr h))
      refine ⟨summandEmb B k₁ '' W,
        ⟨(isClosedEmbedding_summandEmb B k₁).isClosedMap W hWcl.1,
          (isOpenEmbedding_summandEmb B k₁).isOpenMap W hWcl.2⟩,
        ⟨u, huW, rfl⟩, fun ⟨w, hwW, hwv⟩ ↦ hvW ((summandEmb_injective B k₁ hwv) ▸ hwW)⟩
    · exact ⟨Set.range (summandEmb B k₁), isClopen_range_summandEmb B k₁, ⟨u, rfl⟩,
        fun ⟨w, hw⟩ ↦ coeSummand_ne_of_ne hk w v hw⟩
instance instTotallyDisconnectedSpaceBellCompactSpace :
    TotallyDisconnectedSpace (BellCompactSpace B n) :=
  (totallySeparatedSpace_bellCompactSpace B n).totallyDisconnectedSpace
instance instZeroDimensionalSpaceBellCompactSpace :
    ZeroDimensionalSpace (BellCompactSpace B n) := inferInstance
/-- `BellCompactSpace B n` is nontrivial whenever some summand `B k` (`n ≤ k`) is nontrivial. -/
theorem nontrivial_bellCompactSpace (hnt : ∃ k, n ≤ k ∧ Nontrivial (B k)) :
    Nontrivial (BellCompactSpace B n) := by
  obtain ⟨k, hk, hBk⟩ := hnt
  obtain ⟨x⟩ := StoneSpectrum.nonempty_iff_nontrivial.mpr hBk
  exact ⟨⟨coeSummand ⟨k, hk⟩ x, infty B n, coeSummand_ne_infty ⟨k, hk⟩ x⟩⟩
end

/-! ### 3. Clopen slices, $\sigma$-$n$-linkedness, and countable chain condition -/

section
variable {B : ℕ → Type u} [∀ k, BooleanAlgebra (B k)] {n : ℕ}
/-- Restriction of a clopen set `U` of `BellCompactSpace B n` to the `k`-th summand in `B k`. -/
noncomputable def clopenSlice (U : TopologicalSpace.Clopens (BellCompactSpace B n)) (k : ℕ)
    (hk : n ≤ k) : B k :=
  (StoneSpectrum.clopensOrderIso (B k)).symm
    (TopologicalSpace.Clopens.comap (summandEmb B ⟨k, hk⟩) U)
theorem clopenSlice_def (U : TopologicalSpace.Clopens (BellCompactSpace B n)) (k : ℕ)
    (hk : n ≤ k) : clopenSlice U k hk = (StoneSpectrum.clopensOrderIso (B k)).symm
      (TopologicalSpace.Clopens.comap (summandEmb B ⟨k, hk⟩) U) := by rfl
@[simp, grind =] theorem mem_clopenSlice_iff
    {U : TopologicalSpace.Clopens (BellCompactSpace B n)} {k : ℕ} {hk : n ≤ k}
    {x : StoneSpectrum (B k)} : clopenSlice U k hk ∈ x ↔ coeSummand ⟨k, hk⟩ x ∈ U := by
  rw [clopenSlice_def, StoneSpectrum.mem_clopensOrderIso_symm_iff,
    TopologicalSpace.Clopens.mem_comap, summandEmb_apply]
@[simp] theorem clopenSlice_bot (k : ℕ) (hk : n ≤ k) :
    clopenSlice (⊥ : TopologicalSpace.Clopens (BellCompactSpace B n)) k hk = ⊥ := by
  rw [clopenSlice_def, BotHomClass.map_bot, OrderIso.map_bot]
@[simp] theorem clopenSlice_top (k : ℕ) (hk : n ≤ k) :
    clopenSlice (⊤ : TopologicalSpace.Clopens (BellCompactSpace B n)) k hk = ⊤ := by
  rw [clopenSlice_def, TopHomClass.map_top, OrderIso.map_top]
@[simp] theorem clopenSlice_inf (U V : TopologicalSpace.Clopens (BellCompactSpace B n))
    (k : ℕ) (hk : n ≤ k) : clopenSlice (U ⊓ V) k hk = clopenSlice U k hk ⊓ clopenSlice V k hk := by
  apply StoneSpectrum.basicClopen_injective; ext x
  simp only [StoneSpectrum.coe_basicClopen, StoneSpectrum.mem_basicSet, StoneSpectrum.inf_mem_iff,
    mem_clopenSlice_iff]; exact Iff.rfl
theorem clopenSlice_finsetInf {ι : Type*} (s : Finset ι)
    (f : ι → TopologicalSpace.Clopens (BellCompactSpace B n)) (k : ℕ) (hk : n ≤ k) :
    clopenSlice (s.inf f) k hk = s.inf fun i ↦ clopenSlice (f i) k hk := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ _ ih => simp [ih]

/-- If every `B k` (`n ≤ k`) is nontrivial, every nonempty clopen subset of
`BellCompactSpace B n` has a nonzero slice in some summand `k ≥ n`. -/
theorem exists_clopenSlice_ne_bot (hnt : ∀ k, n ≤ k → Nontrivial (B k))
    {U : TopologicalSpace.Clopens (BellCompactSpace B n)} (hU : U ≠ ⊥) :
    ∃ (k : ℕ) (hk : n ≤ k), clopenSlice U k hk ≠ ⊥ := by
  by_contra hnone; push Not at hnone
  have hnotMem : ∀ (k : ℕ) (hk : n ≤ k) (x : StoneSpectrum (B k)),
      coeSummand ⟨k, hk⟩ x ∉ U := fun k hk x hxU ↦
    x.bot_notMem (hnone k hk ▸ mem_clopenSlice_iff.mpr hxU)
  obtain ⟨z, hzU⟩ := Set.nonempty_iff_ne_empty.mpr fun h ↦ hU (TopologicalSpace.Clopens.ext h)
  have hinfU : infty B n ∈ (U : Set (BellCompactSpace B n)) := by
    rcases eq_infty_or_exists_coeSummand z with rfl | ⟨⟨k, hk⟩, x, rfl⟩
    exacts [hzU, False.elim (hnotMem k hk x hzU)]
  obtain ⟨F, hKF⟩ := BellTailSum.exists_finset_subset_biUnion_range_mk_of_isCompact
    ((OnePoint.isOpen_iff_of_mem hinfU).mp U.isClopen.isOpen |>.2)
  let k : ℕ := max n (F.sup (fun j ↦ j.1) + 1); have hk : n ≤ k := le_max_left _ _
  have hkF : (⟨k, hk⟩ : {j : ℕ // n ≤ j}) ∉ F := fun hmem ↦
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right n _)).not_ge
      (Finset.le_sup (f := fun j : {j : ℕ // n ≤ j} ↦ j.1) hmem)
  obtain ⟨x⟩ := StoneSpectrum.nonempty_iff_nontrivial.mpr (hnt k hk)
  refine hnotMem k hk x (by_contra fun hpnot ↦ ?_)
  obtain ⟨_, hjF, _, hy⟩ := Set.mem_iUnion₂.mp (hKF (hpnot : BellTailSum.mk ⟨k, hk⟩ x ∈ _))
  exact hkF ((BellTailSum.fst_eq_of_mk_eq hy).symm ▸ hjF)

variable (B n) in
/-- If every `B k` (`n ≤ k`) is nontrivial and $\sigma$-$k$-linked, then
`TopologicalSpace.Clopens (BellCompactSpace B n)` is $\sigma$-$n$-linked. -/
theorem isSigmaLinked_clopens_bellCompactSpace (hnt : ∀ k, n ≤ k → Nontrivial (B k))
    (hlink : ∀ k, n ≤ k → BooleanAlgebra.IsSigmaLinked k (B k)) :
    BooleanAlgebra.IsSigmaLinked n (TopologicalSpace.Clopens (BellCompactSpace B n)) := by
  classical
  choose L hLcov hLlink using fun j : {k : ℕ // n ≤ k} ↦ (hlink j.1 j.2).mono j.2
  have : Nonempty ({k : ℕ // n ≤ k} × ℕ) := ⟨(⟨n, le_rfl⟩, 0)⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ({k : ℕ // n ≤ k} × ℕ)
  let D : ℕ → Set (TopologicalSpace.Clopens (BellCompactSpace B n)) :=
    fun i ↦ {U | U ≠ ⊥ ∧ clopenSlice U (e i).1.1 (e i).1.2 ∈ L (e i).1 (e i).2}
  refine ⟨D, fun U hU ↦ ?_, fun i F hFD hFne hFcard hFbot ↦ ?_⟩
  · obtain ⟨k, hk, hne⟩ := exists_clopenSlice_ne_bot hnt hU
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hLcov ⟨k, hk⟩ hne)
    obtain ⟨i, hi⟩ := he (⟨k, hk⟩, m)
    exact Set.mem_iUnion.mpr ⟨i, by dsimp only [D]; rw [hi]; exact ⟨hU, hm⟩⟩
  · let j := (e i).1; let G : Finset (B j.1) := F.image fun U ↦ clopenSlice U j.1 j.2
    have hGinf : G.inf id ≠ ⊥ := hLlink j (e i).2 G (by
      rintro b hb; rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨U, hUF, rfl⟩
      exact (hFD hUF).2) (hFne.image _) (Finset.card_image_le.trans hFcard)
    have hEq : G.inf id = clopenSlice (F.inf id) j.1 j.2 := by
      dsimp only [G]; rw [Finset.inf_image, clopenSlice_finsetInf]; rfl
    rw [hEq, hFbot, clopenSlice_bot] at hGinf; exact hGinf rfl

variable (B n) in
/-- If every `B k` (`n ≤ k`) is nontrivial and satisfies `IsBooleanCCC`, then
`TopologicalSpace.Clopens (BellCompactSpace B n)` satisfies `IsBooleanCCC`. -/
theorem isBooleanCCC_clopens_bellCompactSpace (hnt : ∀ k, n ≤ k → Nontrivial (B k))
    (hccc : ∀ k, n ≤ k → Order.PataraiaAntimatroidSikorski.IsBooleanCCC (B k)) :
    Order.PataraiaAntimatroidSikorski.IsBooleanCCC
      (TopologicalSpace.Clopens (BellCompactSpace B n)) := by
  intro D hD
  have hex : ∀ U : D, ∃ j : {k : ℕ // n ≤ k}, clopenSlice U.1 j.1 j.2 ≠ ⊥ := fun U ↦
    let ⟨k, hk, hne⟩ := exists_clopenSlice_ne_bot hnt (fun hbot ↦ hD.1 (hbot ▸ U.2))
    ⟨⟨k, hk⟩, hne⟩
  let pick : D → {k : ℕ // n ≤ k} := fun U ↦ Classical.choose (hex U)
  have hfib : ∀ j : {k : ℕ // n ≤ k}, Countable (pick ⁻¹' {j}) := fun j ↦ by
    let f : pick ⁻¹' {j} → B j.1 := fun U ↦ clopenSlice U.1.1 j.1 j.2
    refine (hccc j.1 j.2).countable_index f (fun ⟨⟨U, hU⟩, hj⟩ hbot ↦ ?_) (fun U₁ U₂ hne ↦ ?_)
    · change pick ⟨U, hU⟩ = j at hj; subst hj; exact Classical.choose_spec (hex ⟨U, hU⟩) hbot
    · have hdisj : Disjoint U₁.1.1 U₂.1.1 :=
        hD.2 U₁.1.2 U₂.1.2 (fun h ↦ hne (Subtype.ext (Subtype.ext h)))
      change Disjoint (f U₁) (f U₂); rw [disjoint_iff]
      change clopenSlice U₁.1.1 j.1 j.2 ⊓ clopenSlice U₂.1.1 j.1 j.2 = ⊥
      rw [← clopenSlice_inf, disjoint_iff.mp hdisj, clopenSlice_bot]
  have huniv : (Set.univ : Set D) = ⋃ j : {k : ℕ // n ≤ k}, pick ⁻¹' {j} := by ext U; simp
  exact Set.countable_coe_iff.mp <| Set.countable_univ_iff.mp <|
    huniv ▸ Set.countable_iUnion fun j ↦ Set.countable_coe_iff.mp (hfib j)
end

/-! ### 4. Embedding `B m` into `Clopens (BellCompactSpace B m)` and non-embeddability -/

section
variable (B : ℕ → Type u) [∀ k, BooleanAlgebra (B k)]

private noncomputable def collapseFun (m : ℕ) (hm : Nontrivial (B m))
    (z : BellCompactSpace B m) : StoneSpectrum (B m) :=
  let x₀ := Classical.choice (StoneSpectrum.nonempty_iff_nontrivial.mpr hm)
  OnePoint.elim z x₀ fun p ↦ if h : p.fst.1 = m then h ▸ p.snd else x₀

private lemma collapseFun_coeSummand (m : ℕ) (hm : Nontrivial (B m)) (x : StoneSpectrum (B m)) :
    collapseFun B m hm (coeSummand ⟨m, le_rfl⟩ x) = x := by
  change OnePoint.elim (OnePoint.some (BellTailSum.mk ⟨m, le_rfl⟩ x)) _ _ = x
  rw [OnePoint.elim_some]; simp

private lemma collapseFun_of_notMem (m : ℕ) (hm : Nontrivial (B m)) {z : BellCompactSpace B m}
    (hz : z ∉ Set.range (summandEmb B ⟨m, le_rfl⟩)) :
    collapseFun B m hm z = Classical.choice (StoneSpectrum.nonempty_iff_nontrivial.mpr hm) := by
  rcases eq_infty_or_exists_coeSummand z with rfl | ⟨⟨k, hmk⟩, x, rfl⟩
  · rfl
  · have hk : k ≠ m := fun h ↦ hz ⟨h ▸ x, by subst h; rfl⟩
    change OnePoint.elim (OnePoint.some (BellTailSum.mk ⟨k, hmk⟩ x)) _ _ = _
    rw [OnePoint.elim_some]; simp [hk]

private lemma continuous_collapseFun (m : ℕ) (hm : Nontrivial (B m)) :
    Continuous (collapseFun B m hm) := by
  classical
  rw [continuous_def]; intro V hV
  let x₀ := Classical.choice (StoneSpectrum.nonempty_iff_nontrivial.mpr hm)
  let emb := summandEmb B ⟨m, le_rfl⟩
  have hpre : collapseFun B m hm ⁻¹' V =
      if x₀ ∈ V then (emb '' V) ∪ (Set.range emb)ᶜ else emb '' V := by
    ext z; by_cases hz : z ∈ Set.range emb
    · rcases hz with ⟨x, rfl⟩
      have hcol : collapseFun B m hm (emb x) = x := collapseFun_coeSummand B m hm x
      have hmem : emb x ∈ emb '' V ↔ x ∈ V :=
        (summandEmb_injective B ⟨m, le_rfl⟩).mem_set_image
      split_ifs <;> simp [hcol, hmem]
    · have hcol : collapseFun B m hm z = x₀ := collapseFun_of_notMem B m hm hz
      have hnmem : z ∉ emb '' V := fun ⟨x, _, hx⟩ ↦ hz ⟨x, hx⟩
      split_ifs with hx₀ <;> simp [hcol, hx₀, hz, hnmem]
  rw [hpre]
  have hUop : IsOpen (emb '' V) := (isOpenEmbedding_summandEmb B ⟨m, le_rfl⟩).isOpenMap V hV
  split_ifs
  · exact hUop.union (isClopen_range_summandEmb B ⟨m, le_rfl⟩).1.isOpen_compl
  · exact hUop

/-- Continuous surjection `BellCompactSpace B m → StoneSpectrum (B m)` collapsing the complement of
the `m`-th summand to a fixed ultrafilter. -/
noncomputable def collapseToSummand (m : ℕ) (hm : Nontrivial (B m)) :
    C(BellCompactSpace B m, StoneSpectrum (B m)) where
  toFun := collapseFun B m hm
  continuous_toFun := continuous_collapseFun B m hm
@[simp, grind =] theorem collapseToSummand_coeSummand (m : ℕ) (hm : Nontrivial (B m))
    (x : StoneSpectrum (B m)) : collapseToSummand B m hm (coeSummand ⟨m, le_rfl⟩ x) = x :=
  collapseFun_coeSummand B m hm x
theorem collapseToSummand_surjective (m : ℕ) (hm : Nontrivial (B m)) :
    Function.Surjective (collapseToSummand B m hm) :=
  fun x ↦ ⟨coeSummand ⟨m, le_rfl⟩ x, collapseToSummand_coeSummand B m hm x⟩

/-- Injective bounded lattice homomorphism from `B m` into
`TopologicalSpace.Clopens (BellCompactSpace B m)`. -/
noncomputable def stoneToClopensBellCompact (m : ℕ) (hm : Nontrivial (B m)) :
    BoundedLatticeHom (B m) (TopologicalSpace.Clopens (BellCompactSpace B m)) :=
  (TopologicalSpace.Clopens.comap (collapseToSummand B m hm)).comp
    (StoneSpectrum.clopensOrderIso (B m) :
      BoundedLatticeHom (B m) (TopologicalSpace.Clopens (StoneSpectrum (B m))))
@[simp, grind =] theorem stoneToClopensBellCompact_apply (m : ℕ) (hm : Nontrivial (B m))
    (a : B m) : stoneToClopensBellCompact B m hm a =
      TopologicalSpace.Clopens.comap (collapseToSummand B m hm)
        (StoneSpectrum.basicClopen a) := by rfl
theorem clopenSlice_stoneToClopensBellCompact (m : ℕ) (hm : Nontrivial (B m)) (a : B m) :
    clopenSlice (stoneToClopensBellCompact B m hm a) m le_rfl = a := by
  apply StoneSpectrum.basicClopen_injective; ext x; simp
theorem stoneToClopensBellCompact_injective (m : ℕ) (hm : Nontrivial (B m)) :
    Function.Injective (stoneToClopensBellCompact B m hm) := fun a b hab ↦ by
  rw [← clopenSlice_stoneToClopensBellCompact B m hm a, hab,
    clopenSlice_stoneToClopensBellCompact B m hm b]

/-- If `m < n`, every `B k` (`m ≤ k`) is nontrivial, `B m` is not $\sigma$-$(m + 1)$-linked, and
every `B k` (`n ≤ k`) is $\sigma$-$k$-linked, then `Clopens (BellCompactSpace B m)` cannot embed
into `Clopens (BellCompactSpace B n)`. -/
theorem not_exists_injective_boundedLatticeHom_clopens_bellCompactSpace {m n : ℕ} (hmn : m < n)
    (hnt : ∀ k, m ≤ k → Nontrivial (B k)) (hnot : ¬ BooleanAlgebra.IsSigmaLinked (m + 1) (B m))
    (hlink : ∀ k, n ≤ k → BooleanAlgebra.IsSigmaLinked k (B k)) :
    ¬ ∃ φ : BoundedLatticeHom (TopologicalSpace.Clopens (BellCompactSpace B m))
        (TopologicalSpace.Clopens (BellCompactSpace B n)), Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  have hCn := isSigmaLinked_clopens_bellCompactSpace B n
    (fun k hk ↦ hnt k (hmn.le.trans hk)) hlink
  exact hnot <| BooleanAlgebra.isSigmaLinked_of_injective_hom
    (φ.comp (stoneToClopensBellCompact B m (hnt m le_rfl)))
    (hφ.comp (stoneToClopensBellCompact_injective B m (hnt m le_rfl))) (hCn.mono hmn)

/-! ### 5. Quotient maps $X_m \to X_n$ for $m \le n$ -/

private def bellQuotientFun {m n : ℕ} (z : BellCompactSpace B m) : BellCompactSpace B n :=
  OnePoint.elim z (infty B n) fun p ↦
    if hnk : n ≤ p.fst.1 then coeSummand ⟨p.fst.1, hnk⟩ p.snd else infty B n
private lemma bellQuotientFun_coeSummand_of_le {m n k : ℕ} (hmk : m ≤ k) (hnk : n ≤ k)
    (x : StoneSpectrum (B k)) :
    bellQuotientFun B (m := m) (n := n) (coeSummand ⟨k, hmk⟩ x) = coeSummand ⟨k, hnk⟩ x := by
  change OnePoint.elim (OnePoint.some (BellTailSum.mk ⟨k, hmk⟩ x)) _ _ = _
  rw [OnePoint.elim_some]; simp [hnk]
private lemma bellQuotientFun_coeSummand_of_lt {m n k : ℕ} (hmk : m ≤ k) (hkn : k < n)
    (x : StoneSpectrum (B k)) :
    bellQuotientFun B (m := m) (n := n) (coeSummand ⟨k, hmk⟩ x) = infty B n := by
  change OnePoint.elim (OnePoint.some (BellTailSum.mk ⟨k, hmk⟩ x)) _ _ = _
  rw [OnePoint.elim_some]; simp [not_le.mpr hkn]

private lemma continuous_bellQuotientFun {m n : ℕ} (hmn : m ≤ n) :
    Continuous (bellQuotientFun B (m := m) (n := n)) := by
  let f : OnePoint (BellTailSum B m) → OnePoint (BellTailSum B n) :=
    bellQuotientFun B (m := m) (n := n)
  suffices Continuous f from this
  rw [OnePoint.continuous_iff]; refine ⟨?_, ?_⟩
  · have hinf : f OnePoint.infty = (OnePoint.infty : OnePoint (BellTailSum B n)) := rfl
    rw [hinf, hasBasis_coclosedCompact.tendsto_iff OnePoint.hasBasis_nhds_infty]
    rintro S ⟨-, hScmp⟩
    obtain ⟨F, hSF⟩ := BellTailSum.exists_finset_subset_biUnion_range_mk_of_isCompact hScmp
    refine ⟨⋃ j ∈ F, Set.range (BellTailSum.mk ⟨j.1, hmn.trans j.2⟩),
      ⟨F.finite_toSet.isClosed_biUnion fun _ _ ↦
          (BellTailSum.isClosedEmbedding_mk _).isClosed_range,
        F.isCompact_biUnion fun _ _ ↦ isCompact_range (BellTailSum.continuous_mk _)⟩,
      fun p hp ↦ ?_⟩
    let k := p.fst.1; let hmk := p.fst.2; let x := p.snd
    have hp_eq : p = BellTailSum.mk ⟨k, hmk⟩ x := (BellTailSum.mk_fst_snd p).symm
    change f (p : OnePoint (BellTailSum B m)) ∈
      ((↑) '' Sᶜ : Set (OnePoint (BellTailSum B n))) ∪ {OnePoint.infty}
    rw [hp_eq]; by_cases hnk : n ≤ k
    · rw [show f (BellTailSum.mk ⟨k, hmk⟩ x : OnePoint (BellTailSum B m)) =
          (BellTailSum.mk ⟨k, hnk⟩ x : OnePoint (BellTailSum B n)) from
        bellQuotientFun_coeSummand_of_le B hmk hnk x]
      refine Or.inl ⟨BellTailSum.mk ⟨k, hnk⟩ x, fun hpS ↦ hp ?_, rfl⟩
      obtain ⟨j, hjF, _, hy⟩ := Set.mem_iUnion₂.mp (hSF hpS)
      obtain rfl := BellTailSum.fst_eq_of_mk_eq hy.symm
      exact Set.mem_iUnion₂.mpr ⟨⟨k, hnk⟩, hjF, x, rfl⟩
    · rw [show f (BellTailSum.mk ⟨k, hmk⟩ x : OnePoint (BellTailSum B m)) =
          (OnePoint.infty : OnePoint (BellTailSum B n)) from
        bellQuotientFun_coeSummand_of_lt B hmk (not_le.mp hnk) x]
      exact Or.inr rfl
  · refine BellTailSum.continuous_of_forall fun k ↦ ?_
    by_cases hnk : n ≤ k.1
    · exact (continuous_coeSummand ⟨k.1, hnk⟩).congr fun x ↦
        (bellQuotientFun_coeSummand_of_le B k.2 hnk x).symm
    · exact continuous_const.congr fun x ↦
        (bellQuotientFun_coeSummand_of_lt B k.2 (not_le.mp hnk) x).symm

/-- Canonical continuous quotient map `BellCompactSpace B m → BellCompactSpace B n` for `m ≤ n`,
collapsing `infty B m` and summands `k < n` to `infty B n`. -/
def bellQuotientMap {m n : ℕ} (hmn : m ≤ n) : C(BellCompactSpace B m, BellCompactSpace B n) where
  toFun := bellQuotientFun B
  continuous_toFun := continuous_bellQuotientFun B hmn
@[simp, grind =] theorem bellQuotientMap_infty {m n : ℕ} (hmn : m ≤ n) :
    bellQuotientMap B hmn (infty B m) = infty B n := by rfl
@[simp, grind =] theorem bellQuotientMap_coeSummand_of_le {m n : ℕ} (hmn : m ≤ n) {k : ℕ}
    (hmk : m ≤ k) (hnk : n ≤ k) (x : StoneSpectrum (B k)) :
    bellQuotientMap B hmn (coeSummand ⟨k, hmk⟩ x) = coeSummand ⟨k, hnk⟩ x :=
  bellQuotientFun_coeSummand_of_le B hmk hnk x
@[simp, grind =] theorem bellQuotientMap_coeSummand_of_lt {m n : ℕ} (hmn : m ≤ n) {k : ℕ}
    (hmk : m ≤ k) (hkn : k < n) (x : StoneSpectrum (B k)) :
    bellQuotientMap B hmn (coeSummand ⟨k, hmk⟩ x) = infty B n :=
  bellQuotientFun_coeSummand_of_lt B hmk hkn x

theorem bellQuotientMap_surjective {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (bellQuotientMap B hmn) := fun y ↦ by
  rcases eq_infty_or_exists_coeSummand y with rfl | ⟨⟨k, hnk⟩, x, rfl⟩
  · exact ⟨infty B m, bellQuotientMap_infty B hmn⟩
  · exact ⟨coeSummand ⟨k, hmn.trans hnk⟩ x,
      bellQuotientMap_coeSummand_of_le B hmn (hmn.trans hnk) hnk x⟩
@[simp] theorem bellQuotientMap_id (n : ℕ) :
    bellQuotientMap B (le_refl n) = ContinuousMap.id (BellCompactSpace B n) := by
  ext z; rcases eq_infty_or_exists_coeSummand z with rfl | ⟨⟨k, hk⟩, x, rfl⟩
  · exact bellQuotientMap_infty B (le_refl n)
  · exact bellQuotientMap_coeSummand_of_le B (le_refl n) hk hk x
theorem bellQuotientMap_comp {m n r : ℕ} (hmn : m ≤ n) (hnr : n ≤ r) :
    (bellQuotientMap B hnr).comp (bellQuotientMap B hmn) = bellQuotientMap B (hmn.trans hnr) := by
  ext z; rcases eq_infty_or_exists_coeSummand z with rfl | ⟨⟨k, hmk⟩, x, rfl⟩
  · simp
  · by_cases hnk : n ≤ k
    · by_cases hrk : r ≤ k <;> simp [hnk, hrk, not_le.mp]
    · simp [not_le.mp hnk, (not_le.mp hnk).trans_le hnr]
theorem isQuotientMap_bellQuotientMap {m n : ℕ} (hmn : m ≤ n) :
    Topology.IsQuotientMap (bellQuotientMap B hmn) :=
  (bellQuotientMap B hmn).continuous.isClosedMap.isQuotientMap
    (bellQuotientMap B hmn).continuous (bellQuotientMap_surjective B hmn)
theorem clopensComap_bellQuotientMap_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (TopologicalSpace.Clopens.comap (bellQuotientMap B hmn)) := by
  intro U V h; refine TopologicalSpace.Clopens.ext (Set.ext fun y ↦ ?_)
  obtain ⟨z, rfl⟩ := bellQuotientMap_surjective B hmn y
  have hz : z ∈ TopologicalSpace.Clopens.comap (bellQuotientMap B hmn) U ↔
      z ∈ TopologicalSpace.Clopens.comap (bellQuotientMap B hmn) V := by rw [h]
  simpa only [TopologicalSpace.Clopens.mem_comap, SetLike.mem_coe] using hz
end

end Papers.arxiv_2303_08491
