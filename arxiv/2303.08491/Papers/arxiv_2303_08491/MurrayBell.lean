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

public import PaperLib.Order.BooleanAlgebra.BellSubalgebras
public import PaperLib.Topology.Compactification.UltrafilterRemainder
public import PaperLib.Topology.ContinuousMap.FSpace
public import Papers.arxiv_2303_08491.BellSpaces

import Mathlib.RingTheory.Bezout
import Mathlib.Topology.TietzeExtension

/-!
# Murray Bell's Decreasing Sequence of Subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$

Formalization of Section 5 ("Murray Bell's answer", lines 444--509) of Klaas Pieter Hart,
*Many subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$* (`arXiv:2303.08491v4`):

1. **The $F$-space property of $\alpha^*$**: for any discrete space $\alpha$,
   `{U : Ultrafilter α // U.IsFree}` is an $F$-space (`isFSpace_ultrafilterRemainder`), proved via
   `StoneCech.isFSpace_of_discrete` and the Tietze extension theorem.
2. **Vertical lines and continuous surjections $\omega^* \twoheadrightarrow X_n$**: decomposing
   `NatGrid := {k : ℕ // 1 ≤ k} × ℕ` into vertical lines $V_k = \{k\} \times \omega$, their
   remainders $V_k^*$ are pairwise disjoint clopen copies of $\omega^*$ whose union omits a point
   of `NatGrid*`. For any sequence `B` of Boolean subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$,
   the Stone-dual surjections $V_k^* \twoheadrightarrow \mathrm{Spec}_{\mathrm{B}}(B_k)$ extend
   continuously to `bellFirstRemainderSurjection` onto $X_1$, yielding commuting surjections
   `bellRemainderSurjection` onto every $X_n$ ($n \ge 1$).
3. **Instantiation with Bell's (1983) sequence**: pulling clopen sets of `bellSpace n` back along
   `bellRemainderSurjection` gives a decreasing sequence `bellModFinSubalgebra` ($n \ge 1$) of
   nontrivial ccc subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$ where `bellModFinSubalgebra n`
   is $\sigma$-$n$-linked ($n \ge 2$) and not $\sigma$-$(n + 1)$-linked ($n \ge 1$), hence
   non-embeddable for $1 \le m < n$, and the 0-indexed chain
   `exists_bell_decreasing_nat_chain_pwModFin`.

## Axiom profile

- Sections 1--3 (`isFSpace_ultrafilterRemainder`, `NatGrid`, `verticalLine*`,
  `bellFirstRemainderSurjection*`, `bellRemainderSurjection*`,
  `bellQuotientMap_comp_bellRemainderSurjection`) use only standard Lean axioms.
- Section 4 (`bellBaseSeq`, `bellSpace`, `bellClopensToFiniteQuotient`, `bellModFinSubalgebra`,
  and downstream theorems) uses one allowlisted Bell (1983) megatheorem
  (`Order.Ideal.bell_1983_exists_ccc_not_isSigmaLinked_two`) in
  `PaperLib.Order.BooleanAlgebra.BellSubalgebras` (the $n \ge 2$ $\sigma$-$n$-linked hierarchy
  `Order.Ideal.bell_1983_exists_isSigmaLinked_not_succ` is proved there under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2303_08491

open Filter Function Set TopologicalSpace Topology

/-! ### 1. The $F$-space property of free-ultrafilter remainders -/

/-- For any discrete space `α`, the free-ultrafilter remainder `{U : Ultrafilter α // U.IsFree}`
is an $F$-space: the restriction ring homomorphism from `C(Ultrafilter α, ℝ)` is surjective by
the Tietze extension theorem, and `Ultrafilter α ≃ₜ StoneCech α` is an $F$-space. -/
theorem isFSpace_ultrafilterRemainder (α : Type*) [TopologicalSpace α] [DiscreteTopology α] :
    TopologicalSpace.IsFSpace {U : Ultrafilter α // U.IsFree} := by
  have hF_sc : TopologicalSpace.IsFSpace (StoneCech α) := StoneCech.isFSpace_of_discrete
  have hF_uf : TopologicalSpace.IsFSpace (Ultrafilter α) :=
    (TopologicalSpace.compactificationEquivStoneCechOfDiscrete (I := α)).toHomeomorph.isFSpace_iff
      |>.mpr hF_sc
  have hBez_uf : IsBezout C(Ultrafilter α, ℝ) := hF_uf.isBezout_continuousMap
  let r : C(Ultrafilter α, ℝ) →+* C({U : Ultrafilter α // U.IsFree}, ℝ) :=
    { toFun := fun g ↦ g.restrict {U : Ultrafilter α | U.IsFree}
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hr : Function.Surjective r := fun f ↦
    f.exists_restrict_eq (Ultrafilter.isClosed_setOf_isFree α)
  exact ⟨Function.Surjective.isBezout r hr⟩

/-! ### 2. The grid $\mathbb{N}_{\ge 1} \times \mathbb{N}$ and vertical lines $V_k^*$ -/

/-- The countable discrete grid $\mathbb{N}_{\ge 1} \times \mathbb{N}$. -/
abbrev NatGrid : Type := {k : ℕ // 1 ≤ k} × ℕ

/-- Explicit bijection between `NatGrid` ($\mathbb{N}_{\ge 1} \times \mathbb{N}$) and `ℕ`. -/
@[expose] def natGridEquivNat : NatGrid ≃ ℕ :=
  (Equiv.prodCongr
    { toFun := fun k ↦ k.1 - 1
      invFun := fun n ↦ ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n)⟩
      left_inv := fun ⟨_, hk⟩ ↦ Subtype.ext (Nat.sub_add_cancel hk)
      right_inv := fun n ↦ Nat.add_sub_cancel n 1 }
    (Equiv.refl ℕ)).trans Nat.pairEquiv

private lemma continuous_ultrafilter_map {α β : Type*} (f : α → β) :
    Continuous (Ultrafilter.map f) := by
  refine continuous_generateFrom_iff.mpr fun _ ht ↦ ?_
  rcases ht with ⟨s, rfl⟩
  exact ultrafilter_isOpen_basic (f ⁻¹' s)

private lemma isFree_ultrafilter_map_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {U : Ultrafilter α} (hU : U.IsFree) :
    (U.map f).IsFree := by
  rw [Ultrafilter.isFree_iff_notMem_of_finite] at hU ⊢
  exact fun s hs hmem ↦ hU (f ⁻¹' s) (hs.preimage hf.injOn) hmem

/-- Canonical homeomorphism
`{U : Ultrafilter ℕ // U.IsFree} ≃ₜ {U : Ultrafilter NatGrid // U.IsFree}` induced by
`natGridEquivNat.symm`. -/
def omegaStarGridHomeomorph :
    {U : Ultrafilter ℕ // U.IsFree} ≃ₜ {U : Ultrafilter NatGrid // U.IsFree} where
  toFun U := ⟨U.1.map natGridEquivNat.symm,
    isFree_ultrafilter_map_of_injective natGridEquivNat.symm.injective U.2⟩
  invFun U := ⟨U.1.map natGridEquivNat,
    isFree_ultrafilter_map_of_injective natGridEquivNat.injective U.2⟩
  left_inv U := Subtype.ext <| by simp [Ultrafilter.map_map]
  right_inv U := Subtype.ext <| by simp [Ultrafilter.map_map]
  continuous_toFun :=
    ((continuous_ultrafilter_map natGridEquivNat.symm).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_ultrafilter_map natGridEquivNat).comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem coe_omegaStarGridHomeomorph_apply (U : {U : Ultrafilter ℕ // U.IsFree}) :
    (omegaStarGridHomeomorph U : Ultrafilter NatGrid) = U.1.map natGridEquivNat.symm := by rfl

@[simp, grind =]
theorem coe_omegaStarGridHomeomorph_symm_apply (U : {U : Ultrafilter NatGrid // U.IsFree}) :
    (omegaStarGridHomeomorph.symm U : Ultrafilter ℕ) = U.1.map natGridEquivNat := by rfl

/-- The $k$-th vertical line $V_k = \{k\} \times \mathbb{N}$ inside `NatGrid`. -/
@[expose] def verticalLine (k : {k : ℕ // 1 ≤ k}) : Set NatGrid := {p | p.1 = k}

@[simp, grind =]
theorem mem_verticalLine_iff (k : {k : ℕ // 1 ≤ k}) (p : NatGrid) :
    p ∈ verticalLine k ↔ p.1 = k := Iff.rfl

/-- The free-ultrafilter remainder $V_k^* = \{U \in \mathrm{NatGrid}^* : V_k \in U\}$ of the $k$-th
vertical line. -/
@[expose] def verticalLineStar (k : {k : ℕ // 1 ≤ k}) :
    Set {U : Ultrafilter NatGrid // U.IsFree} :=
  {U | verticalLine k ∈ U.1}

@[simp, grind =]
theorem mem_verticalLineStar_iff (k : {k : ℕ // 1 ≤ k})
    (U : {U : Ultrafilter NatGrid // U.IsFree}) :
    U ∈ verticalLineStar k ↔ verticalLine k ∈ U.1 := Iff.rfl

/-- Every remainder $V_k^*$ is clopen in `{U : Ultrafilter NatGrid // U.IsFree}`. -/
theorem isClopen_verticalLineStar (k : {k : ℕ // 1 ≤ k}) :
    IsClopen (verticalLineStar k) :=
  ⟨(ultrafilter_isClosed_basic (verticalLine k)).preimage continuous_subtype_val,
    (ultrafilter_isOpen_basic (verticalLine k)).preimage continuous_subtype_val⟩

/-- The remainders $V_k^*$ ($k \ge 1$) are pairwise disjoint. -/
theorem pairwise_disjoint_verticalLineStar :
    Pairwise (Disjoint on verticalLineStar) := by
  intro k₁ k₂ hne
  change Disjoint (verticalLineStar k₁) (verticalLineStar k₂)
  rw [Set.disjoint_left]
  intro U h₁ h₂
  have hinter : verticalLine k₁ ∩ verticalLine k₂ ∈ U.1 := Filter.inter_mem h₁ h₂
  have hempty : verticalLine k₁ ∩ verticalLine k₂ = ∅ := by
    ext p
    simp only [mem_inter_iff, mem_verticalLine_iff, mem_empty_iff_false, iff_false, not_and]
    exact fun hp₁ hp₂ ↦ hne (hp₁.symm.trans hp₂)
  exact U.1.empty_notMem (hempty ▸ hinter)

private lemma isFree_map_snd_of_mem_verticalLineStar {k : {k : ℕ // 1 ≤ k}}
    {U : {U : Ultrafilter NatGrid // U.IsFree}} (hU : U ∈ verticalLineStar k) :
    (U.1.map Prod.snd).IsFree := by
  rw [Ultrafilter.isFree_iff_notMem_of_finite]
  intro s hs hmem
  have hfin : (verticalLine k ∩ Prod.snd ⁻¹' s).Finite := by
    refine (hs.image fun n : ℕ ↦ (k, n)).subset ?_
    rintro ⟨j, n⟩ ⟨hj, hn⟩
    obtain rfl : j = k := hj
    exact ⟨n, hn, rfl⟩
  exact (Ultrafilter.isFree_iff_notMem_of_finite U.1).mp U.2 _ hfin (Filter.inter_mem hU hmem)

private lemma map_pair_map_snd_eq {k : {k : ℕ // 1 ≤ k}}
    {U : {U : Ultrafilter NatGrid // U.IsFree}} (hU : U ∈ verticalLineStar k) :
    (U.1.map Prod.snd).map (fun n : ℕ ↦ (k, n)) = U.1 := by
  ext s
  change {p : NatGrid | (k, p.2) ∈ s} ∈ U.1 ↔ s ∈ U.1
  have hEq : {p : NatGrid | (k, p.2) ∈ s} ∩ verticalLine k = s ∩ verticalLine k := by
    ext ⟨j, n⟩
    simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_verticalLine_iff]
    constructor <;> rintro ⟨h1, rfl⟩ <;> exact ⟨h1, rfl⟩
  exact ⟨fun h ↦ Filter.mem_of_superset (hEq ▸ Filter.inter_mem h hU) Set.inter_subset_left,
    fun h ↦ Filter.mem_of_superset (hEq.symm ▸ Filter.inter_mem h hU) Set.inter_subset_left⟩

/-- Canonical homeomorphism $V_k^* \simeq_t \omega^*$ for each $k \ge 1$. -/
def verticalLineStarHomeomorph (k : {k : ℕ // 1 ≤ k}) :
    verticalLineStar k ≃ₜ {U : Ultrafilter ℕ // U.IsFree} where
  toFun U := ⟨U.1.1.map Prod.snd, isFree_map_snd_of_mem_verticalLineStar U.2⟩
  invFun V :=
    ⟨⟨V.1.map (fun n : ℕ ↦ (k, n)),
        isFree_ultrafilter_map_of_injective (fun _ _ h ↦ (Prod.mk.inj h).2) V.2⟩,
      by
        change (fun n : ℕ ↦ (k, n)) ⁻¹' verticalLine k ∈ V.1
        rw [show (fun n : ℕ ↦ (k, n)) ⁻¹' verticalLine k = Set.univ by ext n; simp]
        exact Filter.univ_mem⟩
  left_inv U := Subtype.ext <| Subtype.ext <| map_pair_map_snd_eq U.2
  right_inv V := Subtype.ext <| by
    change (V.1.map (fun n : ℕ ↦ (k, n))).map Prod.snd = V.1
    rw [Ultrafilter.map_map]; exact Ultrafilter.map_id V.1
  continuous_toFun :=
    ((continuous_ultrafilter_map Prod.snd).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (((continuous_ultrafilter_map (fun n : ℕ ↦ (k, n))).comp
      continuous_subtype_val).subtype_mk _).subtype_mk _

@[simp, grind =]
theorem coe_verticalLineStarHomeomorph_apply (k : {k : ℕ // 1 ≤ k}) (U : verticalLineStar k) :
    (verticalLineStarHomeomorph k U : Ultrafilter ℕ) = U.1.1.map Prod.snd := by rfl

@[simp, grind =]
theorem coe_verticalLineStarHomeomorph_symm_apply (k : {k : ℕ // 1 ≤ k})
    (V : {U : Ultrafilter ℕ // U.IsFree}) :
    ((verticalLineStarHomeomorph k).symm V : {U : Ultrafilter NatGrid // U.IsFree}).1 =
      V.1.map (fun n : ℕ ↦ (k, n)) := by rfl

/-- The union $\bigcup_{k \ge 1} V_k^*$ is strictly smaller than `NatGrid*`: pushing a free
ultrafilter on `ℕ` along $n \mapsto (n + 1, 0)$ yields a free ultrafilter outside every $V_k^*$. -/
theorem exists_notMem_iUnion_verticalLineStar :
    ∃ U : {U : Ultrafilter NatGrid // U.IsFree},
      U ∉ ⋃ k : {k : ℕ // 1 ≤ k}, verticalLineStar k := by
  obtain ⟨V⟩ := Ultrafilter.nonempty_isFree_nat
  let diag : ℕ → NatGrid := fun n ↦ (⟨n + 1, Nat.succ_le_succ (Nat.zero_le n)⟩, 0)
  have hdiag : Function.Injective diag := fun _ _ h ↦
    Nat.succ.inj (congrArg (fun p : NatGrid ↦ p.1.1) h)
  refine ⟨⟨V.1.map diag, isFree_ultrafilter_map_of_injective hdiag V.2⟩, fun hmem ↦ ?_⟩
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
  have hpre : diag ⁻¹' verticalLine k ⊆ {k.1 - 1} := fun n hn ↦ by
    have hval : n + 1 = k.1 := congrArg Subtype.val hn
    exact Set.mem_singleton_iff.mpr (by omega)
  exact (Ultrafilter.isFree_iff_notMem_of_finite V.1).mp V.2 _
    ((Set.finite_singleton (k.1 - 1)).subset hpre) hk

/-! ### 3. Continuous surjections from $\omega^*$ onto `BellCompactSpace` -/

section BellRemainderSurjections

variable (B : ℕ → BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient)

private noncomputable def bellSummandSurjection (k : {k : ℕ // 1 ≤ k}) :
    C({U : Ultrafilter ℕ // U.IsFree}, StoneSpectrum (B k.1)) :=
  (StoneSpectrum.comap (B k.1).subtype).comp
    ⟨(TopologicalSpace.stoneSpectrumFiniteQuotientHomeomorph ℕ).symm,
      (TopologicalSpace.stoneSpectrumFiniteQuotientHomeomorph ℕ).symm.continuous⟩

private lemma bellSummandSurjection_surjective (k : {k : ℕ // 1 ≤ k}) :
    Function.Surjective (bellSummandSurjection B k) :=
  ((StoneSpectrum.surjective_comap_iff_injective (B k.1).subtype).mpr
    Subtype.val_injective).comp
    (TopologicalSpace.stoneSpectrumFiniteQuotientHomeomorph ℕ).symm.surjective

private noncomputable def bellGridFun (U : {U : Ultrafilter NatGrid // U.IsFree}) :
    BellCompactSpace (fun k ↦ ↥(B k)) 1 :=
  @dite _ (∃ k : {k : ℕ // 1 ≤ k}, U ∈ verticalLineStar k) (Classical.propDecidable _)
    (fun h ↦ coeSummand h.choose
      (bellSummandSurjection B h.choose (verticalLineStarHomeomorph h.choose ⟨U, h.choose_spec⟩)))
    (fun _ ↦ infty (fun k ↦ ↥(B k)) 1)

private lemma bellGridFun_of_mem_verticalLineStar {k : {k : ℕ // 1 ≤ k}}
    {U : {U : Ultrafilter NatGrid // U.IsFree}} (hU : U ∈ verticalLineStar k) :
    bellGridFun B U =
      coeSummand k (bellSummandSurjection B k (verticalLineStarHomeomorph k ⟨U, hU⟩)) := by
  have hex : ∃ j : {j : ℕ // 1 ≤ j}, U ∈ verticalLineStar j := ⟨k, hU⟩
  dsimp only [bellGridFun]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hkeq : hex.choose = k := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_verticalLineStar hne) hex.choose_spec hU
  subst hkeq; rfl

private lemma bellGridFun_of_notMem_iUnion {U : {U : Ultrafilter NatGrid // U.IsFree}}
    (hU : U ∉ ⋃ k : {k : ℕ // 1 ≤ k}, verticalLineStar k) :
    bellGridFun B U = infty (fun k ↦ ↥(B k)) 1 := by
  have hnot : ¬ ∃ k : {k : ℕ // 1 ≤ k}, U ∈ verticalLineStar k := fun ⟨k, hk⟩ ↦
    hU (Set.mem_iUnion.mpr ⟨k, hk⟩)
  dsimp only [bellGridFun]
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

private lemma isOpen_verticalLineStar_inter_preimage
    (k : {k : ℕ // 1 ≤ k}) {W : Set (BellCompactSpace (fun k ↦ ↥(B k)) 1)} (hW : IsOpen W) :
    IsOpen (verticalLineStar k ∩ bellGridFun B ⁻¹' W) := by
  let g : C(verticalLineStar k, BellCompactSpace (fun k ↦ ↥(B k)) 1) :=
    (summandEmb (fun j ↦ ↥(B j)) k).comp
      ((bellSummandSurjection B k).comp
        ⟨verticalLineStarHomeomorph k, (verticalLineStarHomeomorph k).continuous⟩)
  have hg_apply : ∀ u : verticalLineStar k,
      g u = coeSummand k (bellSummandSurjection B k (verticalLineStarHomeomorph k u)) := fun u ↦ by
    change summandEmb (fun j ↦ ↥(B j)) k
        (bellSummandSurjection B k (verticalLineStarHomeomorph k u)) = _
    rw [summandEmb_apply]
  have hEq : verticalLineStar k ∩ bellGridFun B ⁻¹' W = Subtype.val '' (g ⁻¹' W) := by
    ext U; constructor
    · rintro ⟨hUk, hUW⟩
      refine ⟨⟨U, hUk⟩, ?_, rfl⟩
      change g ⟨U, hUk⟩ ∈ W
      rw [hg_apply, ← bellGridFun_of_mem_verticalLineStar B hUk]; exact hUW
    · rintro ⟨⟨U, hUk⟩, hUW, rfl⟩
      refine ⟨hUk, ?_⟩
      change bellGridFun B U ∈ W
      rw [bellGridFun_of_mem_verticalLineStar B hUk, ← hg_apply]; exact hUW
  rw [hEq]
  exact (isClopen_verticalLineStar k).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
    (hW.preimage g.continuous)

private lemma continuous_bellGridFun : Continuous (bellGridFun B) := by
  rw [continuous_def]; intro W hW
  by_cases hinf : infty (fun k ↦ ↥(B k)) 1 ∈ W
  · have hK : IsCompact ((OnePoint.some ⁻¹' W)ᶜ : Set (BellTailSum (fun k ↦ ↥(B k)) 1)) :=
      ((OnePoint.isOpen_iff_of_mem hinf).mp hW).2
    obtain ⟨F, hKF⟩ := BellTailSum.exists_finset_subset_biUnion_range_mk_of_isCompact hK
    have hEq : bellGridFun B ⁻¹' W =
        (⋃ k ∈ F, verticalLineStar k)ᶜ ∪
          ⋃ k ∈ F, (verticalLineStar k ∩ bellGridFun B ⁻¹' W) := by
      ext U; constructor
      · intro hUW
        by_cases hUF : U ∈ ⋃ k ∈ F, verticalLineStar k
        · obtain ⟨k, hkF, hUk⟩ := Set.mem_iUnion₂.mp hUF
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkF, hUk, hUW⟩)
        · exact Or.inl hUF
      · rintro (hUF | hUF)
        · by_cases hex : ∃ k : {k : ℕ // 1 ≤ k}, U ∈ verticalLineStar k
          · obtain ⟨k, hUk⟩ := hex
            have hkF : k ∉ F := fun hkF ↦ hUF (Set.mem_iUnion₂.mpr ⟨k, hkF, hUk⟩)
            change bellGridFun B U ∈ W
            rw [bellGridFun_of_mem_verticalLineStar B hUk]
            by_contra hnotW
            have hmemK :
                BellTailSum.mk k (bellSummandSurjection B k
                  (verticalLineStarHomeomorph k ⟨U, hUk⟩)) ∈
                ((OnePoint.some ⁻¹' W)ᶜ : Set (BellTailSum (fun j ↦ ↥(B j)) 1)) := hnotW
            obtain ⟨_, hjF, _, hx⟩ := Set.mem_iUnion₂.mp (hKF hmemK)
            exact hkF ((BellTailSum.fst_eq_of_mk_eq hx).symm ▸ hjF)
          · have hnot : U ∉ ⋃ k : {k : ℕ // 1 ≤ k}, verticalLineStar k := fun h ↦
              hex (Set.mem_iUnion.mp h)
            change bellGridFun B U ∈ W
            rw [bellGridFun_of_notMem_iUnion B hnot]; exact hinf
        · obtain ⟨_, -, -, hUW⟩ := Set.mem_iUnion₂.mp hUF; exact hUW
    rw [hEq]
    exact ((F.finite_toSet.isClosed_biUnion fun k _ ↦
        (isClopen_verticalLineStar k).isClosed).isOpen_compl).union
      (isOpen_biUnion fun k _ ↦ isOpen_verticalLineStar_inter_preimage B k hW)
  · have hEq : bellGridFun B ⁻¹' W =
        ⋃ k : {k : ℕ // 1 ≤ k}, (verticalLineStar k ∩ bellGridFun B ⁻¹' W) := by
      ext U; constructor
      · intro hUW
        by_cases hex : ∃ k : {k : ℕ // 1 ≤ k}, U ∈ verticalLineStar k
        · obtain ⟨k, hUk⟩ := hex; exact Set.mem_iUnion.mpr ⟨k, hUk, hUW⟩
        · exfalso
          have hnot : U ∉ ⋃ k : {k : ℕ // 1 ≤ k}, verticalLineStar k := fun h ↦
            hex (Set.mem_iUnion.mp h)
          exact hinf (bellGridFun_of_notMem_iUnion B hnot ▸ hUW)
      · intro h; obtain ⟨_, _, hUW⟩ := Set.mem_iUnion.mp h; exact hUW
    rw [hEq]
    exact isOpen_iUnion fun k ↦ isOpen_verticalLineStar_inter_preimage B k hW

private lemma bellGridFun_surjective : Function.Surjective (bellGridFun B) := by
  intro z
  rcases eq_infty_or_exists_coeSummand z with rfl | ⟨k, x, rfl⟩
  · obtain ⟨U, hU⟩ := exists_notMem_iUnion_verticalLineStar
    exact ⟨U, bellGridFun_of_notMem_iUnion B hU⟩
  · obtain ⟨V, hV⟩ := bellSummandSurjection_surjective B k x
    let U : verticalLineStar k := (verticalLineStarHomeomorph k).symm V
    refine ⟨U.1, ?_⟩
    rw [bellGridFun_of_mem_verticalLineStar B U.2,
      show (⟨U.1, U.2⟩ : verticalLineStar k) = U from rfl,
      (verticalLineStarHomeomorph k).apply_symm_apply V, hV]

/-- Continuous surjection from $\omega^*$ (`{U : Ultrafilter ℕ // U.IsFree}`) onto
`BellCompactSpace (fun k ↦ ↥(B k)) 1` extending the Stone-dual surjections on the vertical lines
$V_k^*$ and sending points outside $\bigcup_{k \ge 1} V_k^*$ to $\infty_1$. -/
noncomputable def bellFirstRemainderSurjection :
    C({U : Ultrafilter ℕ // U.IsFree}, BellCompactSpace (fun k ↦ ↥(B k)) 1) where
  toFun U := bellGridFun B (omegaStarGridHomeomorph U)
  continuous_toFun := (continuous_bellGridFun B).comp omegaStarGridHomeomorph.continuous

/-- `bellFirstRemainderSurjection B` is surjective onto `BellCompactSpace (fun k ↦ ↥(B k)) 1`. -/
theorem bellFirstRemainderSurjection_surjective :
    Function.Surjective (bellFirstRemainderSurjection B) :=
  (bellGridFun_surjective B).comp omegaStarGridHomeomorph.surjective

/-- Continuous surjection from $\omega^*$ onto `BellCompactSpace (fun k ↦ ↥(B k)) n` for `1 ≤ n`,
obtained by composing `bellFirstRemainderSurjection B` with `bellQuotientMap`. -/
noncomputable def bellRemainderSurjection (n : ℕ) (hn : 1 ≤ n) :
    C({U : Ultrafilter ℕ // U.IsFree}, BellCompactSpace (fun k ↦ ↥(B k)) n) :=
  (bellQuotientMap (fun k ↦ ↥(B k)) hn).comp (bellFirstRemainderSurjection B)

theorem bellRemainderSurjection_def (n : ℕ) (hn : 1 ≤ n) :
    bellRemainderSurjection B n hn =
      (bellQuotientMap (fun k ↦ ↥(B k)) hn).comp (bellFirstRemainderSurjection B) := by rfl

@[simp, grind =]
theorem bellRemainderSurjection_apply (n : ℕ) (hn : 1 ≤ n)
    (U : {U : Ultrafilter ℕ // U.IsFree}) :
    bellRemainderSurjection B n hn U =
      bellQuotientMap (fun k ↦ ↥(B k)) hn (bellFirstRemainderSurjection B U) := by rfl

/-- `bellRemainderSurjection B n hn` is surjective onto `BellCompactSpace (fun k ↦ ↥(B k)) n`. -/
theorem bellRemainderSurjection_surjective (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective (bellRemainderSurjection B n hn) :=
  (bellQuotientMap_surjective (fun k ↦ ↥(B k)) hn).comp
    (bellFirstRemainderSurjection_surjective B)

/-- Commuting triangle linking `bellQuotientMap` and `bellRemainderSurjection`: for `1 ≤ m ≤ n`,
`bellQuotientMap hmn ∘ bellRemainderSurjection m = bellRemainderSurjection n`. -/
theorem bellQuotientMap_comp_bellRemainderSurjection {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (bellQuotientMap (fun k ↦ ↥(B k)) hmn).comp (bellRemainderSurjection B m hm) =
      bellRemainderSurjection B n (hm.trans hmn) := by
  rw [bellRemainderSurjection_def, bellRemainderSurjection_def,
    ← ContinuousMap.comp_assoc, bellQuotientMap_comp]

end BellRemainderSurjections

/-! ### 4. Instantiation with Bell's (1983) subalgebra sequence -/

/-- The sequence of Boolean subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$ extracted from
Murray Bell's (1983) construction (`Order.Ideal.bell_1983_subalgebra_sequence`). -/
noncomputable def bellBaseSeq :
    ℕ → BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient :=
  Order.Ideal.bell_1983_subalgebra_sequence.choose

private lemma bellBaseSeq_spec :
    Order.PataraiaAntimatroidSikorski.IsBooleanCCC (bellBaseSeq 1) ∧
      ¬ BooleanAlgebra.IsSigmaLinked 2 (bellBaseSeq 1) ∧
      ∀ n : ℕ, 2 ≤ n →
        BooleanAlgebra.IsSigmaLinked n (bellBaseSeq n) ∧
          ¬ BooleanAlgebra.IsSigmaLinked (n + 1) (bellBaseSeq n) :=
  Order.Ideal.bell_1983_subalgebra_sequence.choose_spec

private lemma isSigmaLinked_bellBaseSeq {n : ℕ} (hn : 2 ≤ n) :
    BooleanAlgebra.IsSigmaLinked n (bellBaseSeq n) :=
  (bellBaseSeq_spec.2.2 n hn).1

private lemma not_isSigmaLinked_succ_bellBaseSeq {n : ℕ} (hn : 1 ≤ n) :
    ¬ BooleanAlgebra.IsSigmaLinked (n + 1) (bellBaseSeq n) := by
  by_cases h2 : 2 ≤ n
  · exact (bellBaseSeq_spec.2.2 n h2).2
  · obtain rfl : n = 1 := by omega
    exact bellBaseSeq_spec.2.1

private lemma isBooleanCCC_bellBaseSeq {n : ℕ} (hn : 1 ≤ n) :
    Order.PataraiaAntimatroidSikorski.IsBooleanCCC (bellBaseSeq n) := by
  by_cases h2 : 2 ≤ n
  · exact (isSigmaLinked_bellBaseSeq h2).to_isBooleanCCC h2
  · obtain rfl : n = 1 := by omega
    exact bellBaseSeq_spec.1

private lemma nontrivial_bellBaseSeq {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (bellBaseSeq n) := by
  have : Infinite (bellBaseSeq n) :=
    BooleanAlgebra.infinite_of_not_isSigmaLinked (not_isSigmaLinked_succ_bellBaseSeq hn)
  infer_instance

/-- The one-point compactification $X_n = \mathrm{OnePoint}(\bigoplus_{k \ge n} S_k)$ associated
with Bell's sequence `bellBaseSeq`. -/
abbrev bellSpace (n : ℕ) : Type :=
  BellCompactSpace (fun k ↦ ↥(bellBaseSeq k)) n

/-- Stone-dual injective bounded lattice homomorphism from `Clopens (bellSpace n)` into
$\mathcal{P}(\omega)/\mathit{fin}$ induced by `bellRemainderSurjection bellBaseSeq n hn`. -/
noncomputable def bellClopensToFiniteQuotient (n : ℕ) (hn : 1 ≤ n) :
    BoundedLatticeHom (TopologicalSpace.Clopens (bellSpace n))
      (Order.Ideal.finiteIdeal ℕ).BooleanQuotient :=
  BoundedLatticeHom.comp
    { toFun := (Order.Ideal.finiteQuotientOrderIsoClopens ℕ).symm
      map_sup' := fun a b ↦ map_sup _ a b
      map_inf' := fun a b ↦ InfHomClass.map_inf _ a b
      map_top' := TopHomClass.map_top _
      map_bot' := BotHomClass.map_bot _ }
    (TopologicalSpace.Clopens.comap (bellRemainderSurjection bellBaseSeq n hn))

theorem bellClopensToFiniteQuotient_def (n : ℕ) (hn : 1 ≤ n) :
    bellClopensToFiniteQuotient n hn =
      BoundedLatticeHom.comp
        { toFun := (Order.Ideal.finiteQuotientOrderIsoClopens ℕ).symm
          map_sup' := fun a b ↦ map_sup _ a b
          map_inf' := fun a b ↦ InfHomClass.map_inf _ a b
          map_top' := TopHomClass.map_top _
          map_bot' := BotHomClass.map_bot _ }
        (TopologicalSpace.Clopens.comap (bellRemainderSurjection bellBaseSeq n hn)) := by rfl

@[simp, grind =]
theorem bellClopensToFiniteQuotient_apply (n : ℕ) (hn : 1 ≤ n)
    (K : TopologicalSpace.Clopens (bellSpace n)) :
    bellClopensToFiniteQuotient n hn K =
      (Order.Ideal.finiteQuotientOrderIsoClopens ℕ).symm
        (TopologicalSpace.Clopens.comap (bellRemainderSurjection bellBaseSeq n hn) K) := by rfl

/-- `bellClopensToFiniteQuotient n hn` is injective for every `n ≥ 1`. -/
theorem bellClopensToFiniteQuotient_injective (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (bellClopensToFiniteQuotient n hn) := by
  intro U V hUV
  have hcomap :
      TopologicalSpace.Clopens.comap (bellRemainderSurjection bellBaseSeq n hn) U =
        TopologicalSpace.Clopens.comap (bellRemainderSurjection bellBaseSeq n hn) V :=
    (Order.Ideal.finiteQuotientOrderIsoClopens ℕ).symm.injective
      ((bellClopensToFiniteQuotient_apply n hn U).symm.trans
        (hUV.trans (bellClopensToFiniteQuotient_apply n hn V)))
  exact TopologicalSpace.Clopens.ext <|
    Set.preimage_injective.mpr (bellRemainderSurjection_surjective bellBaseSeq n hn)
      (congrArg SetLike.coe hcomap)

/-- Factorization of `bellClopensToFiniteQuotient n` through `bellClopensToFiniteQuotient m`
along `bellQuotientMap` for `1 ≤ m ≤ n`. -/
theorem bellClopensToFiniteQuotient_factor {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    bellClopensToFiniteQuotient n (hm.trans hmn) =
      (bellClopensToFiniteQuotient m hm).comp
        (TopologicalSpace.Clopens.comap (bellQuotientMap (fun k ↦ ↥(bellBaseSeq k)) hmn)) := by
  ext K
  rw [BoundedLatticeHom.comp_apply, bellClopensToFiniteQuotient_apply,
    bellClopensToFiniteQuotient_apply, ← BoundedLatticeHom.comp_apply,
    ← TopologicalSpace.Clopens.comap_comp,
    bellQuotientMap_comp_bellRemainderSurjection bellBaseSeq hm hmn]

/-- The Boolean subalgebra $C_n$ of $\mathcal{P}(\omega)/\mathit{fin}$ realizing
$\mathrm{Clopen}(X_n)$ for $n \ge 1$ (defaulting to $C_1$ at $n = 0$). -/
noncomputable def bellModFinSubalgebra (n : ℕ) :
    BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient :=
  if hn : 1 ≤ n then
    (bellClopensToFiniteQuotient n hn).rangeSubalgebra
  else
    (bellClopensToFiniteQuotient 1 le_rfl).rangeSubalgebra

theorem bellModFinSubalgebra_eq_rangeSubalgebra {n : ℕ} (hn : 1 ≤ n) :
    bellModFinSubalgebra n = (bellClopensToFiniteQuotient n hn).rangeSubalgebra := by
  dsimp only [bellModFinSubalgebra]; split_ifs; rfl

@[simp, grind =]
theorem mem_bellModFinSubalgebra_iff {n : ℕ} (hn : 1 ≤ n)
    {q : (Order.Ideal.finiteIdeal ℕ).BooleanQuotient} :
    q ∈ bellModFinSubalgebra n ↔
      ∃ K : TopologicalSpace.Clopens (bellSpace n), bellClopensToFiniteQuotient n hn K = q := by
  rw [bellModFinSubalgebra_eq_rangeSubalgebra hn, BoundedLatticeHom.mem_rangeSubalgebra]

/-- Canonical order isomorphism `Clopens (bellSpace n) ≃o bellModFinSubalgebra n` for `1 ≤ n`. -/
noncomputable def clopensIsoBellModFinSubalgebra (n : ℕ) (hn : 1 ≤ n) :
    TopologicalSpace.Clopens (bellSpace n) ≃o bellModFinSubalgebra n where
  toEquiv := Equiv.ofBijective
    (fun K ↦ ⟨bellClopensToFiniteQuotient n hn K, (mem_bellModFinSubalgebra_iff hn).mpr ⟨K, rfl⟩⟩)
    ⟨fun _ _ hUV ↦ bellClopensToFiniteQuotient_injective n hn (congrArg Subtype.val hUV),
      fun ⟨_, hq⟩ ↦ let ⟨K, hK⟩ := (mem_bellModFinSubalgebra_iff hn).mp hq; ⟨K, Subtype.ext hK⟩⟩
  map_rel_iff' {U V} := by
    refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.mono (bellClopensToFiniteQuotient n hn) h⟩
    change bellClopensToFiniteQuotient n hn U ≤ bellClopensToFiniteQuotient n hn V at h
    have hinf : bellClopensToFiniteQuotient n hn (U ⊓ V) = bellClopensToFiniteQuotient n hn U := by
      rw [InfHomClass.map_inf, inf_eq_left.mpr h]
    exact inf_eq_left.mp (bellClopensToFiniteQuotient_injective n hn hinf)

@[simp, grind =]
theorem coe_clopensIsoBellModFinSubalgebra_apply (n : ℕ) (hn : 1 ≤ n)
    (K : TopologicalSpace.Clopens (bellSpace n)) :
    (clopensIsoBellModFinSubalgebra n hn K : (Order.Ideal.finiteIdeal ℕ).BooleanQuotient) =
      bellClopensToFiniteQuotient n hn K := by rfl

/-- Every `bellModFinSubalgebra n` (`1 ≤ n`) is nontrivial. -/
theorem nontrivial_bellModFinSubalgebra {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (bellModFinSubalgebra n) := by
  have hbot_ne_top : (⊥ : TopologicalSpace.Clopens (bellSpace n)) ≠ ⊤ := fun h ↦ by
    have hmem : infty (fun k ↦ ↥(bellBaseSeq k)) n ∈
        (⊤ : TopologicalSpace.Clopens (bellSpace n)) := trivial
    rw [← h] at hmem; exact hmem
  exact ⟨⟨clopensIsoBellModFinSubalgebra n hn ⊥, clopensIsoBellModFinSubalgebra n hn ⊤,
    fun h ↦ hbot_ne_top ((clopensIsoBellModFinSubalgebra n hn).injective h)⟩⟩

/-- Antitonicity of `bellModFinSubalgebra`: `1 ≤ m ≤ n` implies
`bellModFinSubalgebra n ≤ bellModFinSubalgebra m`. -/
theorem bellModFinSubalgebra_antitone {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    bellModFinSubalgebra n ≤ bellModFinSubalgebra m := by
  intro q hq
  obtain ⟨K, rfl⟩ := (mem_bellModFinSubalgebra_iff (hm.trans hmn)).mp hq
  refine (mem_bellModFinSubalgebra_iff hm).mpr
    ⟨TopologicalSpace.Clopens.comap (bellQuotientMap (fun k ↦ ↥(bellBaseSeq k)) hmn) K, ?_⟩
  rw [← BoundedLatticeHom.comp_apply, ← bellClopensToFiniteQuotient_factor hm hmn]

/-- Non-embeddability along Bell's sequence: for `1 ≤ m < n`, there is no injective bounded lattice
homomorphism from `bellModFinSubalgebra m` into `bellModFinSubalgebra n`. -/
theorem not_exists_injective_boundedLatticeHom_bellModFinSubalgebra {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) :
    ¬ ∃ φ : BoundedLatticeHom (bellModFinSubalgebra m) (bellModFinSubalgebra n),
      Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  let eM : BoundedLatticeHom (TopologicalSpace.Clopens (bellSpace m)) (bellModFinSubalgebra m) :=
    (clopensIsoBellModFinSubalgebra m hm : BoundedLatticeHom _ _)
  let eN : BoundedLatticeHom (bellModFinSubalgebra n) (TopologicalSpace.Clopens (bellSpace n)) :=
    ((clopensIsoBellModFinSubalgebra n (hm.trans hmn.le)).symm : BoundedLatticeHom _ _)
  exact not_exists_injective_boundedLatticeHom_clopens_bellCompactSpace
    (fun k ↦ ↥(bellBaseSeq k)) hmn
    (fun _ hk ↦ nontrivial_bellBaseSeq (hm.trans hk))
    (not_isSigmaLinked_succ_bellBaseSeq hm)
    (fun _ hk ↦ isSigmaLinked_bellBaseSeq (by omega))
    ⟨(eN.comp φ).comp eM,
      ((clopensIsoBellModFinSubalgebra n (hm.trans hmn.le)).symm.injective.comp hφ).comp
        (clopensIsoBellModFinSubalgebra m hm).injective⟩

/-- For every `n ≥ 2`, `bellModFinSubalgebra n` is $\sigma$-$n$-linked. -/
theorem isSigmaLinked_bellModFinSubalgebra {n : ℕ} (hn : 2 ≤ n) :
    BooleanAlgebra.IsSigmaLinked n (bellModFinSubalgebra n) :=
  ((clopensIsoBellModFinSubalgebra n (by omega)).isSigmaLinked_iff).mp <|
    isSigmaLinked_clopens_bellCompactSpace (fun k ↦ ↥(bellBaseSeq k)) n
      (fun _ hk ↦ nontrivial_bellBaseSeq (by omega))
      (fun _ hk ↦ isSigmaLinked_bellBaseSeq (hn.trans hk))

/-- For every `n ≥ 1`, `bellModFinSubalgebra n` is not $\sigma$-$(n + 1)$-linked. -/
theorem not_isSigmaLinked_succ_bellModFinSubalgebra {n : ℕ} (hn : 1 ≤ n) :
    ¬ BooleanAlgebra.IsSigmaLinked (n + 1) (bellModFinSubalgebra n) := fun hlink ↦
  not_isSigmaLinked_succ_bellBaseSeq hn <|
    BooleanAlgebra.isSigmaLinked_of_injective_hom
      (stoneToClopensBellCompact (fun k ↦ ↥(bellBaseSeq k)) n (nontrivial_bellBaseSeq hn))
      (stoneToClopensBellCompact_injective (fun k ↦ ↥(bellBaseSeq k)) n (nontrivial_bellBaseSeq hn))
      (((clopensIsoBellModFinSubalgebra n hn).isSigmaLinked_iff).mpr hlink)

private lemma isBooleanCCC_of_orderIso {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (e : A ≃o B) (hA : Order.PataraiaAntimatroidSikorski.IsBooleanCCC A) :
    Order.PataraiaAntimatroidSikorski.IsBooleanCCC B := by
  intro D hD
  have hcnt : (e.symm '' D).Countable := by
    refine hA (e.symm '' D) ⟨?_, ?_⟩
    · rintro ⟨b, hbD, hb⟩
      have : b = ⊥ := by simpa using congrArg e hb
      exact hD.1 (this ▸ hbD)
    · rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ hne
      have hdisj : Disjoint b₁ b₂ := hD.2 hb₁ hb₂ fun h ↦ hne (congrArg e.symm h)
      rw [disjoint_iff] at hdisj ⊢
      rw [← OrderIso.map_inf, hdisj, OrderIso.map_bot]
  have hD_eq : D = e '' (e.symm '' D) := by ext b; simp
  exact hD_eq ▸ hcnt.image e

/-- For every `n ≥ 1`, `bellModFinSubalgebra n` satisfies the countable chain condition. -/
theorem isBooleanCCC_bellModFinSubalgebra {n : ℕ} (hn : 1 ≤ n) :
    Order.PataraiaAntimatroidSikorski.IsBooleanCCC (bellModFinSubalgebra n) :=
  isBooleanCCC_of_orderIso (clopensIsoBellModFinSubalgebra n hn) <|
    isBooleanCCC_clopens_bellCompactSpace (fun k ↦ ↥(bellBaseSeq k)) n
      (fun _ hk ↦ nontrivial_bellBaseSeq (hn.trans hk))
      (fun _ hk ↦ isBooleanCCC_bellBaseSeq (hn.trans hk))

/-- **Murray Bell's decreasing $\omega$-chain in $\mathcal{P}(\omega)/\mathit{fin}$**: there is a
decreasing sequence `C : ℕ → BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient`
such that `C (n + 1) ≤ C n` for all `n`, `C m` cannot be embedded into `C n` whenever `m < n`,
`C 0` is ccc but not $\sigma$-$2$-linked, and for every `n ≥ 1`, `C n` is $\sigma$-$(n + 1)$-linked
but not $\sigma$-$(n + 2)$-linked. -/
theorem exists_bell_decreasing_nat_chain_pwModFin :
    ∃ C : ℕ → BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient,
      (∀ n : ℕ, C (n + 1) ≤ C n) ∧
      (∀ m n : ℕ, m < n →
        ¬ ∃ φ : BoundedLatticeHom (C m) (C n), Function.Injective φ) ∧
      Order.PataraiaAntimatroidSikorski.IsBooleanCCC (C 0) ∧
      ¬ BooleanAlgebra.IsSigmaLinked 2 (C 0) ∧
      ∀ n : ℕ, 1 ≤ n →
        BooleanAlgebra.IsSigmaLinked (n + 1) (C n) ∧
          ¬ BooleanAlgebra.IsSigmaLinked (n + 2) (C n) :=
  ⟨fun n ↦ bellModFinSubalgebra (n + 1),
    fun n ↦ bellModFinSubalgebra_antitone (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_succ (n + 1)),
    fun m n hmn ↦ not_exists_injective_boundedLatticeHom_bellModFinSubalgebra
      (Nat.succ_le_succ (Nat.zero_le m)) (Nat.succ_lt_succ hmn),
    isBooleanCCC_bellModFinSubalgebra le_rfl,
    not_isSigmaLinked_succ_bellModFinSubalgebra le_rfl,
    fun _ hn ↦ ⟨isSigmaLinked_bellModFinSubalgebra (by omega),
      not_isSigmaLinked_succ_bellModFinSubalgebra (by omega)⟩⟩

end Papers.arxiv_2303_08491
