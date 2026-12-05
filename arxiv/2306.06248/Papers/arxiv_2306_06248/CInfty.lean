module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achintya Raya Polavarapu, Vladimir G.
   Troitsky, "A representation of sup-completion", arXiv:2306.06248v1,
   https://arxiv.org/abs/2306.06248v1, DOI: https://doi.org/10.1090/proc/16796. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.VectorLattice.FAlgebra
public import PaperLib.Algebra.VectorLattice.Fragment
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.ExtremallyDisconnected

/-!
# Extended-Real Continuous Functions $C^\infty(K)$ and Order-Dense Riesz Representations

Stone–Nakano completeness, continuous extension from open dense subsets, the universally complete
vector lattice and $f$-algebra $C^\infty(K)$ on an extremally disconnected compact Hausdorff space
`K`, and order-dense Riesz representations of vector lattices into $C^\infty(K)$ for
Polavarapu–Troitsky (*A representation of sup-completion*, `arXiv:2306.06248`):

1. **Stone–Nakano completeness on extremally disconnected spaces**: clopen gluing
   `piecewiseClopen`, the clopen-cut infimum `erealContinuousMapInf` and supremum
   `erealContinuousMapSup` giving `CompleteLattice C(K, EReal)`, and Dedekind completeness
   `ConditionallyCompleteLattice C(K, ℝ)` (`exists_isLUB_continuousMapReal`).
2. **Continuous extension from open dense subsets**: unique extension `extendOfDense` of continuous
   functions `C(U, EReal)` from an open dense subset `U ⊆ K` to `C(K, EReal)`, and dense addition
   `denseAdd` on functions exceeding `-∞` on a dense set.
3. **Universally complete space `CInfty K`**: continuous functions `K → EReal` finite on an open
   dense set (equivalently outside a nowhere dense set), equipped with its diamond-free `CommRing`,
   `Algebra ℝ`, `Lattice`, `IsOrderedAddMonoid`, `IsOrderedModule ℝ`, `IsFAlgebra`,
   `ConditionallyCompleteLattice`, `IsArchimedeanLatticeGroup`, clopen band
   indicators/restrictions, and lateral completeness.
4. **Order-dense Riesz representations (`IsOrderDenseRieszRep`)**: regularity (preservation of
   suprema and infima) and the order-ideal property in `CInfty K` for Dedekind complete vector
   lattices.

## Main declarations

- `Papers.«arxiv-2306.06248».piecewiseClopen`,
  `Papers.«arxiv-2306.06248».erealContinuousMapInf`,
  `Papers.«arxiv-2306.06248».isGLB_erealContinuousMapInf`,
  `Papers.«arxiv-2306.06248».erealContinuousMapSup`,
  `Papers.«arxiv-2306.06248».isLUB_erealContinuousMapSup`,
  `Papers.«arxiv-2306.06248».instCompleteLatticeContinuousMapEReal`,
  `Papers.«arxiv-2306.06248».instConditionallyCompleteLatticeContinuousMapReal`,
  `Papers.«arxiv-2306.06248».exists_isLUB_continuousMapReal`
- `Papers.«arxiv-2306.06248».existsUnique_extension_of_isOpen_dense`,
  `Papers.«arxiv-2306.06248».extendOfDense`,
  `Papers.«arxiv-2306.06248».existsUnique_add_of_dense`,
  `Papers.«arxiv-2306.06248».denseAdd`
- `Papers.«arxiv-2306.06248».CInfty`, `Papers.«arxiv-2306.06248».CInfty.finiteLocus`,
  `Papers.«arxiv-2306.06248».CInfty.dense_finiteLocus_iff_isNowhereDense_compl`,
  `Papers.«arxiv-2306.06248».CInfty.clopenIndicator`,
  `Papers.«arxiv-2306.06248».CInfty.restrictClopen`,
  `Papers.«arxiv-2306.06248».CInfty.restrictClopen_eq_mul_clopenIndicator`,
  `Papers.«arxiv-2306.06248».CInfty.toContinuousMap_sSup`,
  `Papers.«arxiv-2306.06248».CInfty.toContinuousMap_sInf`,
  `Papers.«arxiv-2306.06248».CInfty.exists_isLUB_of_pairwise_disjoint`
- `Papers.«arxiv-2306.06248».IsOrderDenseRieszRep`,
  `Papers.«arxiv-2306.06248».isOrderDenseRieszRep_id`,
  `Papers.«arxiv-2306.06248».IsOrderDenseRieszRep.isLUB_image`,
  `Papers.«arxiv-2306.06248».IsOrderDenseRieszRep.exists_eq_of_le_of_le`,
  `Papers.«arxiv-2306.06248».IsOrderDenseRieszRep.exists_eq_of_abs_le`

## Source correspondence

- Section 1 (`main.tex`, lines 126–145) & Section 4 (lines 668–671):
  Dedekind completeness of $C(K)$, construction of the vector lattice and $f$-algebra
  $C^\infty(K)$, and order-dense representations of Dedekind complete vector lattices as ideals in
  $C^\infty(K)$.
- Section 2, `\label{Cinfty-ext}` (lines 229–260): `existsUnique_extension_of_isOpen_dense`,
  `extendOfDense`.
- Section 2, `\label{sum-dense}` (lines 262–275): `existsUnique_add_of_dense`, `denseAdd`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06248

open Set TopologicalSpace VectorLattice
open scoped Topology

/-! ### Clopen Gluing and Stone–Nakano Completeness on Extremally Disconnected Spaces -/

section ClopenGluing

variable {K : Type*} [TopologicalSpace K]

/-- Glue two continuous extended-real functions `f, g : C(K, EReal)` along a clopen subset
`U : Clopens K`, taking values of `f` on `U` and `g` on `Uᶜ`. -/
noncomputable def piecewiseClopen (U : Clopens K) (f g : C(K, EReal)) : C(K, EReal) where
  toFun t := by classical exact if t ∈ U then f t else g t
  continuous_toFun := by
    classical
    rw [continuous_def]
    intro W hW
    have hpre : (fun t : K ↦ if t ∈ U then f t else g t) ⁻¹' W =
        ((U : Set K) ∩ f ⁻¹' W) ∪ ((U : Set K)ᶜ ∩ g ⁻¹' W) := by
      ext t; by_cases ht : t ∈ U <;> simp [ht]
    rw [hpre]
    exact (U.isOpen.inter (hW.preimage f.continuous)).union
      (U.isClosed.isOpen_compl.inter (hW.preimage g.continuous))

/-- Evaluating `piecewiseClopen U f g` at `t ∈ U` yields `f t`. -/
@[simp] lemma piecewiseClopen_of_mem (U : Clopens K) (f g : C(K, EReal)) {t : K} (ht : t ∈ U) :
    piecewiseClopen U f g t = f t := by simp [piecewiseClopen, ht]

/-- Evaluating `piecewiseClopen U f g` at `t ∉ U` yields `g t`. -/
@[simp] lemma piecewiseClopen_of_notMem (U : Clopens K) (f g : C(K, EReal)) {t : K} (ht : t ∉ U) :
    piecewiseClopen U f g t = g t := by simp [piecewiseClopen, ht]

private noncomputable def extendClopenConst (V : Clopens K) (u : C(V, EReal)) (c : EReal) :
    C(K, EReal) where
  toFun t := by classical exact if ht : t ∈ V then u ⟨t, ht⟩ else c
  continuous_toFun := by
    classical
    rw [continuous_def]
    intro W hW
    have hopen_sub : IsOpen (Subtype.val '' (u ⁻¹' W)) :=
      V.isOpen.isOpenMap_subtype_val _ (hW.preimage u.continuous)
    by_cases hc : c ∈ W
    · have hpre : (fun t : K ↦ if ht : t ∈ V then u ⟨t, ht⟩ else c) ⁻¹' W =
          Subtype.val '' (u ⁻¹' W) ∪ (V : Set K)ᶜ := by
        ext t; by_cases ht : t ∈ V
        · simp [ht]
        · simp [ht, hc, show t ∉ (V : Set K) from ht]
      rw [hpre]; exact hopen_sub.union V.isClosed.isOpen_compl
    · have hpre : (fun t : K ↦ if ht : t ∈ V then u ⟨t, ht⟩ else c) ⁻¹' W =
          Subtype.val '' (u ⁻¹' W) := by
        ext t; by_cases ht : t ∈ V <;> simp [ht, hc]
      rw [hpre]; exact hopen_sub

private lemma extendClopenConst_of_mem (V : Clopens K) (u : C(V, EReal)) (c : EReal) {t : K}
    (ht : t ∈ V) : extendClopenConst V u c t = u ⟨t, ht⟩ := by
  classical
  exact dite_eq_left_of_eq_true (eq_true ht)

private lemma extendClopenConst_of_notMem (V : Clopens K) (u : C(V, EReal)) (c : EReal) {t : K}
    (ht : t ∉ V) : extendClopenConst V u c t = c := by
  classical
  exact dite_eq_right_of_eq_false (eq_false ht)

private lemma isOpen_erealCutSet (G : Set C(K, EReal)) (r : ℝ) :
    IsOpen {t : K | ∃ v ∈ G, v t < (r : EReal)} := by
  have heq : {t : K | ∃ v ∈ G, v t < (r : EReal)} = ⋃ v ∈ G, v ⁻¹' Iio (r : EReal) := by
    ext t; simp
  rw [heq]
  exact isOpen_biUnion fun v _ ↦ isOpen_Iio.preimage v.continuous

private lemma erealCutSet_mono (G : Set C(K, EReal)) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    {t : K | ∃ v ∈ G, v t < (r₁ : EReal)} ⊆ {t : K | ∃ v ∈ G, v t < (r₂ : EReal)} := by
  rintro t ⟨v, hv, hlt⟩
  exact ⟨v, hv, hlt.trans_le (EReal.coe_le_coe_iff.mpr hr)⟩

private lemma isOpen_bot_lt_inter (u₁ u₂ : C(K, EReal)) :
    IsOpen ({t : K | ⊥ < u₁ t} ∩ {t : K | ⊥ < u₂ t}) :=
  (isOpen_Ioi.preimage u₁.continuous).inter (isOpen_Ioi.preimage u₂.continuous)

end ClopenGluing

section StoneNakano

variable {K : Type*} [TopologicalSpace K] [ExtremallyDisconnected K]

/-- Greatest lower bound in `C(K, EReal)` on an extremally disconnected space `K`, constructed via
the clopen-cut formula $w(t) = \inf\{r \in \mathbb{R} \mid t \in \overline{\bigcup_{v \in G}
\{v < r\}}\}$. -/
noncomputable def erealContinuousMapInf (G : Set C(K, EReal)) : C(K, EReal) where
  toFun t := sInf {(r : EReal) | (r : ℝ) (_ : t ∈ closure {s : K | ∃ v ∈ G, v s < (r : EReal)})}
  continuous_toFun := by
    let U : ℝ → Set K := fun r ↦ {s : K | ∃ v ∈ G, v s < (r : EReal)}
    rw [OrderTopology.continuous_iff]
    intro a
    refine ⟨?_, ?_⟩
    · have hle : {t : K | sInf {(r : EReal) | (r : ℝ) (_ : t ∈ closure (U r))} ≤ a} =
          ⋂ (r : ℝ) (_ : a < (r : EReal)), closure (U r) := by
        ext t; simp only [mem_ofPred_eq, mem_iInter]
        refine ⟨fun h r har ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨_, ⟨r', ht', rfl⟩, hr'r⟩ := sInf_lt_iff.mp (h.trans_lt har)
          exact closure_mono (erealCutSet_mono G (EReal.coe_lt_coe_iff.mp hr'r).le) ht'
        · by_contra! hlt
          obtain ⟨r, har, hrw⟩ := EReal.exists_between_coe_real hlt
          exact hrw.not_ge (sInf_le ⟨r, h r har, rfl⟩)
      have hgt : (fun t : K ↦
            sInf {(r : EReal) | (r : ℝ) (_ : t ∈ closure (U r))}) ⁻¹' Ioi a =
          {t : K | sInf {(r : EReal) | (r : ℝ) (_ : t ∈ closure (U r))} ≤ a}ᶜ := by
        ext t; simp
      rw [hgt, hle]
      exact (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure).isOpen_compl
    · have hlt : (fun t : K ↦
            sInf {(r : EReal) | (r : ℝ) (_ : t ∈ closure (U r))}) ⁻¹' Iio a =
          ⋃ (r : ℝ) (_ : (r : EReal) < a), closure (U r) := by
        ext t
        simp only [mem_preimage, mem_Iio, sInf_lt_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
        exact ⟨fun ⟨_, ⟨r, htr, rfl⟩, hra⟩ ↦ ⟨r, hra, htr⟩,
          fun ⟨r, hra, htr⟩ ↦ ⟨(r : EReal), ⟨r, htr, rfl⟩, hra⟩⟩
      rw [hlt]
      exact isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦
        ExtremallyDisconnected.open_closure (U r) (isOpen_erealCutSet G r)

/-- On an extremally disconnected space `K`, `erealContinuousMapInf G` is the greatest lower bound
of `G` in `C(K, EReal)`. -/
theorem isGLB_erealContinuousMapInf (G : Set C(K, EReal)) :
    IsGLB G (erealContinuousMapInf G) := by
  refine ⟨fun v hv t ↦ ?_, fun b hb t ↦ ?_⟩
  · by_contra! hlt
    obtain ⟨r, hvr, hrw⟩ := EReal.exists_between_coe_real hlt
    exact hrw.not_ge (sInf_le ⟨r, subset_closure ⟨v, hv, hvr⟩, rfl⟩)
  · refine le_sInf ?_
    rintro _ ⟨r, htr, rfl⟩
    have hsub : {s : K | ∃ v ∈ G, v s < (r : EReal)} ⊆ {s : K | b s ≤ (r : EReal)} :=
      fun s ⟨v, hv, hvs⟩ ↦ (hb hv s).trans hvs.le
    exact closure_minimal hsub (isClosed_Iic.preimage b.continuous) htr

/-- Least upper bound in `C(K, EReal)` on an extremally disconnected space `K`, obtained from
`erealContinuousMapInf` via negation duality. -/
noncomputable def erealContinuousMapSup (G : Set C(K, EReal)) : C(K, EReal) :=
  -erealContinuousMapInf (Neg.neg '' G)

/-- On an extremally disconnected space `K`, `erealContinuousMapSup G` is the least upper bound of
`G` in `C(K, EReal)`. -/
theorem isLUB_erealContinuousMapSup (G : Set C(K, EReal)) :
    IsLUB G (erealContinuousMapSup G) := by
  have hglb := isGLB_erealContinuousMapInf (Neg.neg '' G)
  refine ⟨fun v hv t ↦ ?_, fun b hb t ↦ ?_⟩
  · simpa [erealContinuousMapSup] using EReal.neg_le_neg_iff.mpr (hglb.1 ⟨v, hv, rfl⟩ t)
  · have hlb : -b ∈ lowerBounds (Neg.neg '' G) := by
      rintro _ ⟨v, hv, rfl⟩ s; exact EReal.neg_le_neg_iff.mpr (hb hv s)
    simpa [erealContinuousMapSup] using EReal.neg_le_neg_iff.mpr (hglb.2 hlb t)

/-- Stone–Nakano complete lattice structure on `C(K, EReal)` for extremally disconnected `K`,
reusing the pointwise `Lattice C(K, EReal)` instance. -/
noncomputable scoped instance instCompleteLatticeContinuousMapEReal :
    CompleteLattice C(K, EReal) where
  __ := (inferInstance : Lattice C(K, EReal))
  sSup := erealContinuousMapSup
  isLUB_sSup := isLUB_erealContinuousMapSup
  sInf := erealContinuousMapInf
  isGLB_sInf := isGLB_erealContinuousMapInf
  top := ContinuousMap.const K ⊤
  le_top _ _ := le_top
  bot := ContinuousMap.const K ⊥
  bot_le _ _ := bot_le

/-- Evaluating `⊤ : C(K, EReal)` at any point yields `⊤`. -/
@[scoped simp] lemma continuousMapEReal_top_apply (t : K) : (⊤ : C(K, EReal)) t = ⊤ := rfl
/-- Evaluating `⊥ : C(K, EReal)` at any point yields `⊥`. -/
@[scoped simp] lemma continuousMapEReal_bot_apply (t : K) : (⊥ : C(K, EReal)) t = ⊥ := rfl

private lemma sSup_realToEReal_ne_bot_ne_top {S : Set C(K, ℝ)} (hne : S.Nonempty)
    (hbdd : BddAbove S) (t : K) :
    let emb : C(K, ℝ) → C(K, EReal) := fun f ↦
      ⟨fun s ↦ (f s : EReal), continuous_coe_real_ereal.comp f.continuous⟩
    sSup (emb '' S) t ≠ ⊥ ∧ sSup (emb '' S) t ≠ ⊤ := by
  intro emb
  obtain ⟨f₀, hf₀⟩ := hne
  obtain ⟨u, hu⟩ := hbdd
  refine ⟨((EReal.bot_lt_coe (f₀ t)).trans_le
    ((le_sSup ⟨f₀, hf₀, rfl⟩ : emb f₀ ≤ sSup (emb '' S)) t)).ne', ?_⟩
  have hw_le : sSup (emb '' S) ≤ emb u := by
    refine sSup_le ?_; rintro _ ⟨f, hf, rfl⟩ s; exact EReal.coe_le_coe_iff.mpr (hu hf s)
  exact ((hw_le t).trans_lt (EReal.coe_lt_top (u t))).ne

private lemma continuous_toReal_sSup_of_bdd {S : Set C(K, ℝ)} (hne : S.Nonempty)
    (hbdd : BddAbove S) :
    Continuous fun t : K ↦
      (sSup ((fun f : C(K, ℝ) ↦ (⟨fun s ↦ (f s : EReal),
        continuous_coe_real_ereal.comp f.continuous⟩ : C(K, EReal))) '' S) t).toReal := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  obtain ⟨hbot, htop⟩ := sSup_realToEReal_ne_bot_ne_top hne hbdd t
  exact (EReal.tendsto_toReal htop hbot).comp (ContinuousMap.continuous _).continuousAt

private lemma isLUB_realContinuousMapSup_of_bdd {S : Set C(K, ℝ)} (hne : S.Nonempty)
    (hbdd : BddAbove S) :
    IsLUB S
      { toFun := fun t ↦
          (sSup ((fun f : C(K, ℝ) ↦ (⟨fun s ↦ (f s : EReal),
            continuous_coe_real_ereal.comp f.continuous⟩ : C(K, EReal))) '' S) t).toReal
        continuous_toFun := continuous_toReal_sSup_of_bdd hne hbdd } := by
  let emb : C(K, ℝ) → C(K, EReal) := fun f ↦
    ⟨fun s ↦ (f s : EReal), continuous_coe_real_ereal.comp f.continuous⟩
  let w : C(K, EReal) := sSup (emb '' S)
  refine ⟨fun f hf t ↦ ?_, fun b hb t ↦ ?_⟩
  · obtain ⟨hbot, htop⟩ := sSup_realToEReal_ne_bot_ne_top hne hbdd t
    change f t ≤ (w t).toReal
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]
    exact (le_sSup ⟨f, hf, rfl⟩ : emb f ≤ w) t
  · obtain ⟨hbot, htop⟩ := sSup_realToEReal_ne_bot_ne_top hne hbdd t
    change (w t).toReal ≤ b t
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]
    have hw_b : w ≤ emb b := by
      refine sSup_le ?_; rintro _ ⟨f, hf, rfl⟩ s; exact EReal.coe_le_coe_iff.mpr (hb hf s)
    exact hw_b t

/-- Stone–Nakano Dedekind completeness of $C(K) = C(K, \mathbb{R})$ on an extremally disconnected
space `K`: every nonempty bounded-above subset of `C(K, ℝ)` admits a least upper bound in
`C(K, ℝ)`. -/
theorem exists_isLUB_continuousMapReal {S : Set C(K, ℝ)} (hne : S.Nonempty) (hbdd : BddAbove S) :
    ∃ g : C(K, ℝ), IsLUB S g :=
  ⟨_, isLUB_realContinuousMapSup_of_bdd hne hbdd⟩

/-- Stone–Nakano Dedekind completeness of $C(K) = C(K, \mathbb{R})$ on an extremally disconnected
space `K`, reusing the pointwise `Lattice C(K, ℝ)` instance. -/
noncomputable scoped instance instConditionallyCompleteLatticeContinuousMapReal :
    ConditionallyCompleteLattice C(K, ℝ) where
  __ := (inferInstance : Lattice C(K, ℝ))
  sSup S := by
    classical
    exact if h : S.Nonempty ∧ BddAbove S then
      { toFun := fun t ↦
          (sSup ((fun f : C(K, ℝ) ↦ (⟨fun s ↦ (f s : EReal),
            continuous_coe_real_ereal.comp f.continuous⟩ : C(K, EReal))) '' S) t).toReal
        continuous_toFun := by exact continuous_toReal_sSup_of_bdd h.1 h.2 }
    else 0
  sInf S := by
    classical
    exact if h : S.Nonempty ∧ BddBelow S then
      -{ toFun := fun t ↦
          (sSup ((fun f : C(K, ℝ) ↦ (⟨fun s ↦ (f s : EReal),
            continuous_coe_real_ereal.comp f.continuous⟩ : C(K, EReal))) '' (Neg.neg '' S))
            t).toReal
         continuous_toFun := by
           exact continuous_toReal_sSup_of_bdd (h.1.image Neg.neg)
             (let ⟨l, hl⟩ := h.2; ⟨-l, by rintro _ ⟨f, hf, rfl⟩ t; exact neg_le_neg (hl hf t)⟩) }
    else 0
  isLUB_csSup S hne hbdd := by
    classical
    change IsLUB S (if h : S.Nonempty ∧ BddAbove S then _ else 0)
    rw [dite_eq_left_of_eq_true (eq_true ⟨hne, hbdd⟩)]
    exact isLUB_realContinuousMapSup_of_bdd hne hbdd
  isGLB_csInf S hne hbdd := by
    classical
    have hSbdd : BddAbove (Neg.neg '' S) :=
      let ⟨l, hl⟩ := hbdd
      ⟨-l, by rintro _ ⟨f, hf, rfl⟩ t; exact neg_le_neg (hl hf t)⟩
    have hlub := isLUB_realContinuousMapSup_of_bdd (hne.image Neg.neg) hSbdd
    change IsGLB S (if h : S.Nonempty ∧ BddBelow S then _ else 0)
    rw [dite_eq_left_of_eq_true (eq_true ⟨hne, hbdd⟩)]
    refine ⟨fun f hf t ↦ neg_le.mp (hlub.1 ⟨f, hf, rfl⟩ t), fun b hb t ↦ ?_⟩
    have hub : -b ∈ upperBounds (Neg.neg '' S) := by
      rintro _ ⟨f, hf, rfl⟩ s; exact neg_le_neg (hb hf s)
    exact le_neg.mp (hlub.2 hub t)

/-! ### Continuous Extension from Open Dense Subsets and Dense Addition -/

/-- Continuous extension of an extended-real-valued map on an open dense subset `U ⊆ K` of an
extremally disconnected space `K`, defined as the infimum of all global continuous majorants. -/
noncomputable def extendOfDense {U : Set K} (_hUo : IsOpen U) (_hUd : Dense U)
    (u : C(U, EReal)) : C(K, EReal) :=
  sInf {v : C(K, EReal) | ∀ t : U, u t ≤ v t}

/-- Definitional unfolding of `extendOfDense`. -/
lemma extendOfDense_def {U : Set K} (hUo : IsOpen U) (hUd : Dense U) (u : C(U, EReal)) :
    extendOfDense hUo hUd u = sInf {v : C(K, EReal) | ∀ t : U, u t ≤ v t} := rfl

/-- Continuous sum of two functions `u₁, u₂ : C(K, EReal)` whose common locus
`{t | ⊥ < u₁ t} ∩ {t | ⊥ < u₂ t}` is dense in `K`. -/
noncomputable def denseAdd {u₁ u₂ : C(K, EReal)}
    (hUd : Dense ({t : K | ⊥ < u₁ t} ∩ {t : K | ⊥ < u₂ t})) : C(K, EReal) :=
  extendOfDense (by exact isOpen_bot_lt_inter u₁ u₂) hUd
    { toFun := fun t ↦ u₁ t + u₂ t
      continuous_toFun := continuous_iff_continuousAt.mpr fun t ↦
        (EReal.continuousAt_add (.inr t.2.2.ne') (.inl t.2.1.ne')).comp
          ((u₁.continuous.comp continuous_subtype_val).continuousAt.prodMk_nhds
            (u₂.continuous.comp continuous_subtype_val).continuousAt) }

/-- Definitional unfolding of `denseAdd`. -/
lemma denseAdd_def {u₁ u₂ : C(K, EReal)}
    (hUd : Dense ({t : K | ⊥ < u₁ t} ∩ {t : K | ⊥ < u₂ t})) :
    denseAdd hUd =
      sInf {v : C(K, EReal) |
        ∀ t : ↥({t : K | ⊥ < u₁ t} ∩ {t : K | ⊥ < u₂ t}), u₁ t + u₂ t ≤ v t} :=
  rfl

end StoneNakano

section DenseExtension

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]

private lemma exists_clopen_mem_subset {U : Set K} (hUo : IsOpen U) {t : K} (ht : t ∈ U) :
    ∃ V : Clopens K, t ∈ V ∧ (V : Set K) ⊆ U := by
  obtain ⟨F, hF_nhds, hF_closed, hFU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds ht)
  refine ⟨⟨closure (interior F), isClosed_closure,
      ExtremallyDisconnected.open_closure _ isOpen_interior⟩,
    subset_closure (mem_interior_iff_mem_nhds.mpr hF_nhds),
    (closure_mono interior_subset).trans (hF_closed.closure_eq.subset.trans hFU)⟩

/-- Evaluating `extendOfDense hUo hUd u` at any point `t : U` recovers `u t`. -/
@[simp]
lemma extendOfDense_coe {U : Set K} (hUo : IsOpen U) (hUd : Dense U) (u : C(U, EReal)) (t : U) :
    extendOfDense hUo hUd u t = u t := by
  obtain ⟨V, htV, hVU⟩ := exists_clopen_mem_subset hUo t.2
  let uV : C(V, EReal) :=
    ⟨fun x : V ↦ u ⟨x.1, hVU x.2⟩, u.continuous.comp (continuous_inclusion hVU)⟩
  have hvTop_mem : extendClopenConst V uV ⊤ ∈ {v : C(K, EReal) | ∀ s : U, u s ≤ v s} := fun s ↦ by
    by_cases hs : (s : K) ∈ V
    · rw [extendClopenConst_of_mem V uV ⊤ hs]; exact le_of_eq (congrArg u (Subtype.ext rfl))
    · rw [extendClopenConst_of_notMem V uV ⊤ hs]; exact le_top
  have hvBot_lb : ∀ v ∈ {v : C(K, EReal) | ∀ s : U, u s ≤ v s}, extendClopenConst V uV ⊥ ≤ v :=
    fun v hv x ↦ by
      by_cases hx : x ∈ V
      · change extendClopenConst V uV ⊥ x ≤ v x
        rw [extendClopenConst_of_mem V uV ⊥ hx]; exact hv ⟨x, hVU hx⟩
      · change extendClopenConst V uV ⊥ x ≤ v x
        rw [extendClopenConst_of_notMem V uV ⊥ hx]; exact bot_le
  apply le_antisymm
  · have hle : extendOfDense hUo hUd u t ≤ extendClopenConst V uV ⊤ t := sInf_le hvTop_mem t
    rw [extendClopenConst_of_mem V uV ⊤ htV] at hle
    exact hle.trans_eq (congrArg u (Subtype.ext rfl))
  · have hge : extendClopenConst V uV ⊥ t ≤ extendOfDense hUo hUd u t := le_sInf hvBot_lb t
    rw [extendClopenConst_of_mem V uV ⊥ htV] at hge
    exact (le_of_eq (congrArg u (Subtype.ext rfl))).trans hge

/-- Every continuous map `u : C(U, EReal)` on an open dense subset `U` of an extremally
disconnected compact Hausdorff space `K` extends uniquely to `C(K, EReal)`. -/
theorem existsUnique_extension_of_isOpen_dense {U : Set K} (hUo : IsOpen U) (hUd : Dense U)
    (u : C(U, EReal)) : ∃! w : C(K, EReal), ∀ t : U, w t = u t := by
  refine ⟨extendOfDense hUo hUd u, extendOfDense_coe hUo hUd u, fun w hw ↦ ?_⟩
  apply DFunLike.coe_injective
  refine Continuous.ext_on hUd w.continuous (extendOfDense hUo hUd u).continuous fun x hx ↦ ?_
  rw [hw ⟨x, hx⟩, extendOfDense_coe hUo hUd u ⟨x, hx⟩]

/-- Uniqueness characterization of `extendOfDense` by restriction to `U`. -/
lemma eq_extendOfDense_iff {U : Set K} (hUo : IsOpen U) (hUd : Dense U) {u : C(U, EReal)}
    {w : C(K, EReal)} : w = extendOfDense hUo hUd u ↔ ∀ t : U, w t = u t :=
  ⟨by rintro rfl; exact extendOfDense_coe hUo hUd u,
   fun hw ↦ (existsUnique_extension_of_isOpen_dense hUo hUd u).unique hw
     (extendOfDense_coe hUo hUd u)⟩

/-- On `{t | ⊥ < u₁ t} ∩ {t | ⊥ < u₂ t}`, `denseAdd hUd` evaluates to `u₁ t + u₂ t`. -/
@[simp]
lemma denseAdd_apply_of_mem {u₁ u₂ : C(K, EReal)}
    (hUd : Dense ({t : K | ⊥ < u₁ t} ∩ {t : K | ⊥ < u₂ t})) {t : K}
    (ht : t ∈ {t : K | ⊥ < u₁ t} ∩ {t : K | ⊥ < u₂ t}) :
    denseAdd hUd t = u₁ t + u₂ t :=
  extendOfDense_coe (isOpen_bot_lt_inter u₁ u₂) hUd _ ⟨t, ht⟩

/-- If `U = {t | ⊥ < u₁ t} ∩ {t | ⊥ < u₂ t}` is dense in `K`, there exists a unique continuous
function `u : C(K, EReal)` agreeing with `u₁ t + u₂ t` for every `t ∈ U`. -/
theorem existsUnique_add_of_dense {u₁ u₂ : C(K, EReal)}
    (hUd : Dense ({t : K | ⊥ < u₁ t} ∩ {t : K | ⊥ < u₂ t})) :
    ∃! u : C(K, EReal), ∀ t ∈ {t : K | ⊥ < u₁ t} ∩ {t : K | ⊥ < u₂ t}, u t = u₁ t + u₂ t := by
  refine ⟨denseAdd hUd, fun _ ht ↦ denseAdd_apply_of_mem hUd ht, fun u hu ↦ ?_⟩
  rw [denseAdd, eq_extendOfDense_iff]
  exact fun t ↦ hu t.1 t.2

/-- Uniqueness characterization of `denseAdd` by pointwise agreement on the dense locus. -/
lemma eq_denseAdd_iff {u₁ u₂ : C(K, EReal)}
    (hUd : Dense ({t : K | ⊥ < u₁ t} ∩ {t : K | ⊥ < u₂ t})) {u : C(K, EReal)} :
    u = denseAdd hUd ↔ ∀ t ∈ {t : K | ⊥ < u₁ t} ∩ {t : K | ⊥ < u₂ t}, u t = u₁ t + u₂ t :=
  ⟨by rintro rfl _ ht; exact denseAdd_apply_of_mem hUd ht,
   fun hu ↦ (existsUnique_add_of_dense hUd).unique hu (fun _ ht ↦ denseAdd_apply_of_mem hUd ht)⟩

end DenseExtension

/-! ### Universally Complete Space $C^\infty(K)$ (`CInfty K`) -/

/-- The space $C^\infty(K)$ of extended-real-valued continuous functions on `K` that are finite on
a dense (automatically open) subset of `K`. -/
@[ext]
structure CInfty (K : Type*) [TopologicalSpace K] where
  /-- The underlying extended-real-valued continuous function on `K`. -/
  toContinuousMap : C(K, EReal)
  /-- Open-dense finiteness: `toContinuousMap` takes finite values on a dense subset of `K`. -/
  dense_finiteLocus : Dense {t : K | toContinuousMap t ≠ ⊥ ∧ toContinuousMap t ≠ ⊤}

namespace CInfty

section Topological

variable {K : Type*} [TopologicalSpace K]

/-- Pointwise evaluation `FunLike` instance on `CInfty K`. -/
instance instFunLike : FunLike (CInfty K) K EReal where
  coe f := f.toContinuousMap
  coe_injective _ _ h := CInfty.ext (DFunLike.coe_injective h)

/-- Bundled continuous-map class instance on `CInfty K`. -/
instance instContinuousMapClass : ContinuousMapClass (CInfty K) K EReal where
  map_continuous f := f.toContinuousMap.continuous

/-- Evaluating `f.toContinuousMap` agrees with `FunLike` evaluation on `CInfty K`. -/
@[simp] lemma toContinuousMap_apply (f : CInfty K) (t : K) : f.toContinuousMap t = f t := rfl

/-- Evaluating a constructed `CInfty K` element agrees with its underlying continuous map. -/
@[simp] lemma coe_mk (u : C(K, EReal)) (hu : Dense {t : K | u t ≠ ⊥ ∧ u t ≠ ⊤}) (t : K) :
    (⟨u, hu⟩ : CInfty K) t = u t := rfl

/-- `CInfty.toContinuousMap` is injective. -/
lemma toContinuousMap_injective :
    Function.Injective (CInfty.toContinuousMap : CInfty K → C(K, EReal)) :=
  fun _ _ ↦ CInfty.ext

/-- The open dense subset `{t : K | f t ≠ ⊥ ∧ f t ≠ ⊤}` where `f : CInfty K` is finite. -/
def finiteLocus (f : CInfty K) : Set K := {t : K | f t ≠ ⊥ ∧ f t ≠ ⊤}

/-- Definitional unfolding of `CInfty.finiteLocus`. -/
lemma finiteLocus_def (f : CInfty K) : f.finiteLocus = {t : K | f t ≠ ⊥ ∧ f t ≠ ⊤} := rfl

/-- Membership in `f.finiteLocus` means `f t ≠ ⊥ ∧ f t ≠ ⊤`. -/
@[simp, grind =] lemma mem_finiteLocus_iff {f : CInfty K} {t : K} :
    t ∈ f.finiteLocus ↔ f t ≠ ⊥ ∧ f t ≠ ⊤ := Iff.rfl

private lemma isOpen_finiteSet (u : C(K, EReal)) : IsOpen {t : K | u t ≠ ⊥ ∧ u t ≠ ⊤} := by
  have heq : {t : K | u t ≠ ⊥ ∧ u t ≠ ⊤} = u ⁻¹' Ioi ⊥ ∩ u ⁻¹' Iio ⊤ := by
    ext t; simp [bot_lt_iff_ne_bot, lt_top_iff_ne_top]
  rw [heq]
  exact (isOpen_Ioi.preimage u.continuous).inter (isOpen_Iio.preimage u.continuous)

/-- The finite locus of any `f : CInfty K` is an open subset of `K`. -/
theorem isOpen_finiteLocus (f : CInfty K) : IsOpen f.finiteLocus :=
  isOpen_finiteSet f.toContinuousMap

/-- For any continuous `f : C(K, EReal)`, the finite locus `{t | f t ≠ ⊥ ∧ f t ≠ ⊤}` is dense in
`K` if and only if the infinite locus `{t | f t = ⊥ ∨ f t = ⊤}` is nowhere dense. -/
theorem dense_finiteLocus_iff_isNowhereDense_compl (f : C(K, EReal)) :
    Dense {t : K | f t ≠ ⊥ ∧ f t ≠ ⊤} ↔ IsNowhereDense {t : K | f t = ⊥ ∨ f t = ⊤} := by
  have hcompl : ({t : K | f t ≠ ⊥ ∧ f t ≠ ⊤})ᶜ = {t : K | f t = ⊥ ∨ f t = ⊤} := by
    ext t; by_cases hb : f t = ⊥ <;> simp [hb]
  have hopen : IsOpen {t : K | f t ≠ ⊥ ∧ f t ≠ ⊤} := isOpen_finiteSet f
  have hclosed : IsClosed ({t : K | f t ≠ ⊥ ∧ f t ≠ ⊤})ᶜ := hopen.isClosed_compl
  have hiff := isClosed_compl_and_isNowhereDense_compl (s := {t : K | f t ≠ ⊥ ∧ f t ≠ ⊤})
  rw [hcompl] at hclosed hiff
  exact ⟨fun hd ↦ (hiff.mpr ⟨hopen, hd⟩).2, fun hnd ↦ (hiff.mp ⟨hclosed, hnd⟩).2⟩

/-- The infinite locus `{t | f t = ⊥ ∨ f t = ⊤}` of any `f : CInfty K` is nowhere dense. -/
theorem isNowhereDense_compl_finiteLocus (f : CInfty K) :
    IsNowhereDense {t : K | f t = ⊥ ∨ f t = ⊤} :=
  (dense_finiteLocus_iff_isNowhereDense_compl f.toContinuousMap).mp f.dense_finiteLocus

private lemma dense_inter_finiteLocus (f g : CInfty K) :
    Dense (f.finiteLocus ∩ g.finiteLocus) :=
  f.dense_finiteLocus.inter_of_isOpen_left g.dense_finiteLocus f.isOpen_finiteLocus

private lemma isOpen_inter_finiteLocus (f g : CInfty K) :
    IsOpen (f.finiteLocus ∩ g.finiteLocus) :=
  f.isOpen_finiteLocus.inter g.isOpen_finiteLocus

private lemma dense_inter3_finiteLocus (a b c : CInfty K) :
    Dense (a.finiteLocus ∩ b.finiteLocus ∩ c.finiteLocus) :=
  (dense_inter_finiteLocus a b).inter_of_isOpen_left c.dense_finiteLocus
    (isOpen_inter_finiteLocus a b)

private lemma dense_of_le_of_le {f g : CInfty K} {w : C(K, EReal)}
    (hfw : f.toContinuousMap ≤ w) (hwg : w ≤ g.toContinuousMap) :
    Dense {t : K | w t ≠ ⊥ ∧ w t ≠ ⊤} := by
  have hsub : f.finiteLocus ∩ g.finiteLocus ⊆ {t : K | w t ≠ ⊥ ∧ w t ≠ ⊤} := fun t ⟨hft, hgt⟩ ↦
    ⟨((bot_lt_iff_ne_bot.mpr hft.1).trans_le (hfw t)).ne',
     ((hwg t).trans_lt (lt_top_iff_ne_top.mpr hgt.2)).ne⟩
  exact Dense.mono hsub (dense_inter_finiteLocus f g)

/-- Constant real function as an element of `CInfty K`. -/
noncomputable def constReal (r : ℝ) : CInfty K where
  toContinuousMap := ContinuousMap.const K (r : EReal)
  dense_finiteLocus := Dense.mono (fun _ _ ↦ ⟨EReal.coe_ne_bot r, EReal.coe_ne_top r⟩) dense_univ

/-- Evaluating `constReal r` at any point yields `(r : EReal)`. -/
@[simp] lemma constReal_apply (r : ℝ) (t : K) : constReal r t = (r : EReal) := rfl

/-- Zero function in `CInfty K`. -/
noncomputable instance instZero : Zero (CInfty K) where zero := constReal 0

/-- Default inhabited instance on `CInfty K`. -/
noncomputable instance instInhabited : Inhabited (CInfty K) := ⟨0⟩

/-- Constant-one function in `CInfty K`. -/
noncomputable instance instOne : One (CInfty K) where one := constReal 1

/-- Pointwise negation on `CInfty K`. -/
noncomputable instance instNeg : Neg (CInfty K) where
  neg f :=
    { toContinuousMap := -f.toContinuousMap
      dense_finiteLocus := Dense.mono
        (fun _ ht ↦ ⟨by simpa [EReal.neg_eq_bot_iff] using ht.2,
          by simpa [EReal.neg_eq_top_iff] using ht.1⟩) f.dense_finiteLocus }

/-- Pointwise real scalar multiplication on `CInfty K` (with `0 * ±∞ = 0`). -/
noncomputable instance instSMulReal : SMul ℝ (CInfty K) where
  smul r f :=
    { toContinuousMap :=
        { toFun := fun t ↦ (r : EReal) * f t
          continuous_toFun := continuous_iff_continuousAt.mpr fun t ↦
            EReal.Tendsto.const_mul f.toContinuousMap.continuous.continuousAt
              (.inl (EReal.coe_ne_bot r)) (.inl (EReal.coe_ne_top r)) }
      dense_finiteLocus := by
        have hsub : f.finiteLocus ⊆ {t : K | (r : EReal) * f t ≠ ⊥ ∧ (r : EReal) * f t ≠ ⊤} :=
          fun t ht ↦ by
            lift f t to ℝ using ⟨ht.2, ht.1⟩ with x hx
            change (r : EReal) * f t ≠ ⊥ ∧ (r : EReal) * f t ≠ ⊤
            rw [← hx, ← EReal.coe_mul]
            exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
        exact Dense.mono hsub f.dense_finiteLocus }

/-- Pointwise partial order on `CInfty K`. -/
noncomputable instance instPartialOrder : PartialOrder (CInfty K) :=
  PartialOrder.lift CInfty.toContinuousMap toContinuousMap_injective

/-- Pointwise binary supremum on `CInfty K`. -/
noncomputable instance instMax : Max (CInfty K) where
  max f g :=
    { toContinuousMap := f.toContinuousMap ⊔ g.toContinuousMap
      dense_finiteLocus := by
        have hsub : f.finiteLocus ∩ g.finiteLocus ⊆
            {t : K | (f.toContinuousMap ⊔ g.toContinuousMap) t ≠ ⊥ ∧
              (f.toContinuousMap ⊔ g.toContinuousMap) t ≠ ⊤} := fun t ⟨hf, hg⟩ ↦ by
          simp [ContinuousMap.sup_apply, hf.1, hf.2, hg.1, hg.2]
        exact Dense.mono hsub (dense_inter_finiteLocus f g) }

/-- Pointwise binary infimum on `CInfty K`. -/
noncomputable instance instMin : Min (CInfty K) where
  min f g :=
    { toContinuousMap := f.toContinuousMap ⊓ g.toContinuousMap
      dense_finiteLocus := by
        have hsub : f.finiteLocus ∩ g.finiteLocus ⊆
            {t : K | (f.toContinuousMap ⊓ g.toContinuousMap) t ≠ ⊥ ∧
              (f.toContinuousMap ⊓ g.toContinuousMap) t ≠ ⊤} := fun t ⟨hf, hg⟩ ↦ by
          simp [ContinuousMap.inf_apply, hf.1, hf.2, hg.1, hg.2]
        exact Dense.mono hsub (dense_inter_finiteLocus f g) }

/-- Pointwise lattice structure on `CInfty K`. -/
noncomputable instance instLattice : Lattice (CInfty K) :=
  toContinuousMap_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise evaluation of `0 : CInfty K`. -/
@[simp] lemma zero_apply (t : K) : (0 : CInfty K) t = 0 := rfl
/-- Underlying continuous map of `0 : CInfty K`. -/
@[simp] lemma toContinuousMap_zero : (0 : CInfty K).toContinuousMap = 0 := rfl
/-- Pointwise evaluation of `1 : CInfty K`. -/
@[simp] lemma one_apply (t : K) : (1 : CInfty K) t = 1 := rfl
/-- Underlying continuous map of `1 : CInfty K`. -/
@[simp] lemma toContinuousMap_one : (1 : CInfty K).toContinuousMap = 1 := rfl
/-- Pointwise evaluation of `-f` in `CInfty K`. -/
@[simp] lemma neg_apply (f : CInfty K) (t : K) : (-f) t = -f t := rfl
/-- Underlying continuous map of `-f` in `CInfty K`. -/
@[simp] lemma toContinuousMap_neg (f : CInfty K) : (-f).toContinuousMap = -f.toContinuousMap := rfl
/-- Pointwise evaluation of `r • f` in `CInfty K`. -/
@[simp] lemma smul_apply (r : ℝ) (f : CInfty K) (t : K) : (r • f) t = (r : EReal) * f t := rfl
/-- Pointwise evaluation of `f ⊔ g` in `CInfty K`. -/
@[simp] lemma sup_apply (f g : CInfty K) (t : K) : (f ⊔ g) t = f t ⊔ g t := rfl
/-- Underlying continuous map of `f ⊔ g` in `CInfty K`. -/
@[simp] lemma toContinuousMap_sup (f g : CInfty K) :
    (f ⊔ g).toContinuousMap = f.toContinuousMap ⊔ g.toContinuousMap := rfl
/-- Pointwise evaluation of `f ⊓ g` in `CInfty K`. -/
@[simp] lemma inf_apply (f g : CInfty K) (t : K) : (f ⊓ g) t = f t ⊓ g t := rfl
/-- Underlying continuous map of `f ⊓ g` in `CInfty K`. -/
@[simp] lemma toContinuousMap_inf (f g : CInfty K) :
    (f ⊓ g).toContinuousMap = f.toContinuousMap ⊓ g.toContinuousMap := rfl

/-- Pointwise characterization of `≤` in `CInfty K`. -/
lemma le_def {f g : CInfty K} : f ≤ g ↔ ∀ t : K, f t ≤ g t := Iff.rfl

/-- Order comparison in `CInfty K` agrees with `C(K, EReal)`. -/
@[simp] lemma toContinuousMap_le_toContinuousMap {f g : CInfty K} :
    f.toContinuousMap ≤ g.toContinuousMap ↔ f ≤ g := Iff.rfl

/-- Indicator function `1_U : CInfty K` of a clopen subset `U : Clopens K` (`1` on `U`, `0` on
`Uᶜ`). -/
noncomputable def clopenIndicator (U : Clopens K) : CInfty K where
  toContinuousMap := piecewiseClopen U 1 0
  dense_finiteLocus := Dense.mono
    (fun t _ ↦ by
      have h1b : (1 : EReal) ≠ ⊥ := EReal.coe_ne_bot (1 : ℝ)
      have h1t : (1 : EReal) ≠ ⊤ := EReal.coe_ne_top (1 : ℝ)
      by_cases ht : t ∈ U <;> simp [ht, h1b, h1t, EReal.zero_ne_bot, EReal.zero_ne_top])
    dense_univ

/-- Evaluating `clopenIndicator U` on `U` yields `1`. -/
@[simp] lemma clopenIndicator_of_mem (U : Clopens K) {t : K} (ht : t ∈ U) :
    clopenIndicator U t = 1 := piecewiseClopen_of_mem U 1 0 ht

/-- Evaluating `clopenIndicator U` outside `U` yields `0`. -/
@[simp] lemma clopenIndicator_of_notMem (U : Clopens K) {t : K} (ht : t ∉ U) :
    clopenIndicator U t = 0 := piecewiseClopen_of_notMem U 1 0 ht

/-- Band restriction of `f : CInfty K` to a clopen subset `U : Clopens K`, agreeing with `f` on
`U` and vanishing on `Uᶜ`. -/
noncomputable def restrictClopen (U : Clopens K) (f : CInfty K) : CInfty K where
  toContinuousMap := piecewiseClopen U f.toContinuousMap 0
  dense_finiteLocus := Dense.mono
    (fun t ht ↦ by
      by_cases hU : t ∈ U
      · simpa [hU] using ht
      · simp [hU, EReal.zero_ne_bot, EReal.zero_ne_top]) f.dense_finiteLocus

/-- Evaluating `restrictClopen U f` on `U` yields `f t`. -/
@[simp] lemma restrictClopen_of_mem (U : Clopens K) (f : CInfty K) {t : K} (ht : t ∈ U) :
    restrictClopen U f t = f t := piecewiseClopen_of_mem U f.toContinuousMap 0 ht

/-- Evaluating `restrictClopen U f` outside `U` yields `0`. -/
@[simp] lemma restrictClopen_of_notMem (U : Clopens K) (f : CInfty K) {t : K} (ht : t ∉ U) :
    restrictClopen U f t = 0 := piecewiseClopen_of_notMem U f.toContinuousMap 0 ht

private lemma eq_of_eqOn_dense {f g : CInfty K} {U : Set K} (hU : Dense U)
    (hfg : ∀ t ∈ U, f t = g t) : f = g :=
  CInfty.ext <| DFunLike.coe_injective <|
    Continuous.ext_on hU f.toContinuousMap.continuous g.toContinuousMap.continuous hfg

private lemma le_of_leOn_dense {f g : CInfty K} {U : Set K} (hU : Dense U)
    (hfg : ∀ t ∈ U, f t ≤ g t) : f ≤ g := fun t ↦
  closure_minimal (fun x hx ↦ hfg x hx)
    (isClosed_le f.toContinuousMap.continuous g.toContinuousMap.continuous) (hU t)

end Topological

section ExtremallyDisconnected

variable {K : Type*} [TopologicalSpace K] [ExtremallyDisconnected K]

private lemma dense_sSup_of_nonempty_bddAbove {S : Set (CInfty K)} (hne : S.Nonempty)
    (hbdd : BddAbove S) :
    Dense {t : K | sSup (CInfty.toContinuousMap '' S) t ≠ ⊥ ∧
      sSup (CInfty.toContinuousMap '' S) t ≠ ⊤} := by
  obtain ⟨f₀, hf₀⟩ := hne; obtain ⟨u, hu⟩ := hbdd
  exact dense_of_le_of_le (le_sSup ⟨f₀, hf₀, rfl⟩)
    (by refine sSup_le ?_; rintro _ ⟨f, hf, rfl⟩; exact hu hf)

private lemma dense_sInf_of_nonempty_bddBelow {S : Set (CInfty K)} (hne : S.Nonempty)
    (hbdd : BddBelow S) :
    Dense {t : K | sInf (CInfty.toContinuousMap '' S) t ≠ ⊥ ∧
      sInf (CInfty.toContinuousMap '' S) t ≠ ⊤} := by
  obtain ⟨f₀, hf₀⟩ := hne; obtain ⟨l, hl⟩ := hbdd
  exact dense_of_le_of_le (by refine le_sInf ?_; rintro _ ⟨f, hf, rfl⟩; exact hl hf)
    (sInf_le ⟨f₀, hf₀, rfl⟩)

/-- Dedekind complete lattice structure on `CInfty K`, reusing the pointwise `Lattice (CInfty K)`
instance and agreeing with `sSup`/`sInf` in `C(K, EReal)` on nonempty bounded subsets. -/
noncomputable instance instConditionallyCompleteLattice :
    ConditionallyCompleteLattice (CInfty K) where
  __ := (inferInstance : Lattice (CInfty K))
  sSup S := by
    classical
    exact if h : S.Nonempty ∧ BddAbove S then
      ⟨sSup (CInfty.toContinuousMap '' S), by exact dense_sSup_of_nonempty_bddAbove h.1 h.2⟩
    else 0
  sInf S := by
    classical
    exact if h : S.Nonempty ∧ BddBelow S then
      ⟨sInf (CInfty.toContinuousMap '' S), by exact dense_sInf_of_nonempty_bddBelow h.1 h.2⟩
    else 0
  isLUB_csSup S hne hbdd := by
    classical
    have hw : (if h : S.Nonempty ∧ BddAbove S then
        (⟨sSup (CInfty.toContinuousMap '' S),
          by exact dense_sSup_of_nonempty_bddAbove h.1 h.2⟩ : CInfty K)
        else 0).toContinuousMap = sSup (CInfty.toContinuousMap '' S) := by
      rw [dite_eq_left_of_eq_true (eq_true ⟨hne, hbdd⟩)]
    refine ⟨fun f hf ↦ ?_, fun b hb ↦ ?_⟩ <;> rw [← toContinuousMap_le_toContinuousMap, hw]
    · exact le_sSup ⟨f, hf, rfl⟩
    · refine sSup_le ?_; rintro _ ⟨f, hf, rfl⟩; exact hb hf
  isGLB_csInf S hne hbdd := by
    classical
    have hw : (if h : S.Nonempty ∧ BddBelow S then
        (⟨sInf (CInfty.toContinuousMap '' S),
          by exact dense_sInf_of_nonempty_bddBelow h.1 h.2⟩ : CInfty K)
        else 0).toContinuousMap = sInf (CInfty.toContinuousMap '' S) := by
      rw [dite_eq_left_of_eq_true (eq_true ⟨hne, hbdd⟩)]
    refine ⟨fun f hf ↦ ?_, fun b hb ↦ ?_⟩ <;> rw [← toContinuousMap_le_toContinuousMap, hw]
    · exact sInf_le ⟨f, hf, rfl⟩
    · refine le_sInf ?_; rintro _ ⟨f, hf, rfl⟩; exact hb hf

/-- For any nonempty subset `S : Set (CInfty K)` that is bounded above, the underlying continuous
map of `sSup S` in `CInfty K` equals `sSup (CInfty.toContinuousMap '' S)` in `C(K, EReal)`. -/
theorem toContinuousMap_sSup {S : Set (CInfty K)} (hne : S.Nonempty) (hbdd : BddAbove S) :
    (sSup S).toContinuousMap = sSup (CInfty.toContinuousMap '' S) := by
  classical
  change (if h : S.Nonempty ∧ BddAbove S then
    (⟨sSup (CInfty.toContinuousMap '' S),
      by exact dense_sSup_of_nonempty_bddAbove h.1 h.2⟩ : CInfty K) else 0).toContinuousMap = _
  rw [dite_eq_left_of_eq_true (eq_true ⟨hne, hbdd⟩)]

/-- For any nonempty subset `S : Set (CInfty K)` that is bounded below, the underlying continuous
map of `sInf S` in `CInfty K` equals `sInf (CInfty.toContinuousMap '' S)` in `C(K, EReal)`. -/
theorem toContinuousMap_sInf {S : Set (CInfty K)} (hne : S.Nonempty) (hbdd : BddBelow S) :
    (sInf S).toContinuousMap = sInf (CInfty.toContinuousMap '' S) := by
  classical
  change (if h : S.Nonempty ∧ BddBelow S then
    (⟨sInf (CInfty.toContinuousMap '' S),
      by exact dense_sInf_of_nonempty_bddBelow h.1 h.2⟩ : CInfty K) else 0).toContinuousMap = _
  rw [dite_eq_left_of_eq_true (eq_true ⟨hne, hbdd⟩)]

end ExtremallyDisconnected

section Stonean

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]

/-- Addition on `CInfty K`, defined by unique continuous extension from
`f.finiteLocus ∩ g.finiteLocus`. -/
noncomputable instance instAdd : Add (CInfty K) where
  add f g :=
    let uFG : C(↥(f.finiteLocus ∩ g.finiteLocus), EReal) :=
      { toFun := fun t ↦ f t + g t
        continuous_toFun := continuous_iff_continuousAt.mpr fun t ↦
          (EReal.continuousAt_add (.inr t.2.2.1) (.inl t.2.1.1)).comp
            ((f.toContinuousMap.continuous.comp continuous_subtype_val).continuousAt.prodMk_nhds
              (g.toContinuousMap.continuous.comp continuous_subtype_val).continuousAt) }
    let w := extendOfDense (by exact isOpen_inter_finiteLocus f g)
      (by exact dense_inter_finiteLocus f g) uFG
    { toContinuousMap := w
      dense_finiteLocus := by
        refine Dense.mono (fun t ht ↦ ?_) (dense_inter_finiteLocus f g)
        have hval : w t = f t + g t :=
          extendOfDense_coe (isOpen_inter_finiteLocus f g) (dense_inter_finiteLocus f g) uFG ⟨t, ht⟩
        lift f t to ℝ using ⟨ht.1.2, ht.1.1⟩ with rf
        lift g t to ℝ using ⟨ht.2.2, ht.2.1⟩ with rg
        simp [hval, ← EReal.coe_add] }

/-- Subtraction `f - g = f + (-g)` on `CInfty K`. -/
noncomputable instance instSub : Sub (CInfty K) where sub f g := f + -g

/-- Multiplication on `CInfty K`, defined by unique continuous extension from
`f.finiteLocus ∩ g.finiteLocus`. -/
noncomputable instance instMul : Mul (CInfty K) where
  mul f g :=
    let uFG : C(↥(f.finiteLocus ∩ g.finiteLocus), EReal) :=
      { toFun := fun t ↦ f t * g t
        continuous_toFun := continuous_iff_continuousAt.mpr fun t ↦
          (EReal.continuousAt_mul (.inr t.2.2.1) (.inr t.2.2.2) (.inl t.2.1.1) (.inl t.2.1.2)).comp
            ((f.toContinuousMap.continuous.comp continuous_subtype_val).continuousAt.prodMk_nhds
              (g.toContinuousMap.continuous.comp continuous_subtype_val).continuousAt) }
    let w := extendOfDense (by exact isOpen_inter_finiteLocus f g)
      (by exact dense_inter_finiteLocus f g) uFG
    { toContinuousMap := w
      dense_finiteLocus := by
        refine Dense.mono (fun t ht ↦ ?_) (dense_inter_finiteLocus f g)
        have hval : w t = f t * g t :=
          extendOfDense_coe (isOpen_inter_finiteLocus f g) (dense_inter_finiteLocus f g) uFG ⟨t, ht⟩
        lift f t to ℝ using ⟨ht.1.2, ht.1.1⟩ with rf
        lift g t to ℝ using ⟨ht.2.2, ht.2.1⟩ with rg
        simp [hval, ← EReal.coe_mul] }

/-- On `f.finiteLocus ∩ g.finiteLocus`, addition in `CInfty K` is pointwise. -/
lemma add_apply_of_mem {f g : CInfty K} {t : K} (ht : t ∈ f.finiteLocus ∩ g.finiteLocus) :
    (f + g) t = f t + g t :=
  extendOfDense_coe (isOpen_inter_finiteLocus f g) (dense_inter_finiteLocus f g) _ ⟨t, ht⟩

/-- On `f.finiteLocus ∩ g.finiteLocus`, subtraction in `CInfty K` is pointwise. -/
lemma sub_apply_of_mem {f g : CInfty K} {t : K} (ht : t ∈ f.finiteLocus ∩ g.finiteLocus) :
    (f - g) t = f t - g t := by
  have ht' : t ∈ f.finiteLocus ∩ (-g).finiteLocus :=
    ⟨ht.1, by simpa [EReal.neg_eq_bot_iff] using ht.2.2,
     by simpa [EReal.neg_eq_top_iff] using ht.2.1⟩
  change (f + -g) t = f t - g t
  rw [add_apply_of_mem ht', neg_apply, sub_eq_add_neg]

/-- On `f.finiteLocus ∩ g.finiteLocus`, multiplication in `CInfty K` is pointwise. -/
lemma mul_apply_of_mem {f g : CInfty K} {t : K} (ht : t ∈ f.finiteLocus ∩ g.finiteLocus) :
    (f * g) t = f t * g t :=
  extendOfDense_coe (isOpen_inter_finiteLocus f g) (dense_inter_finiteLocus f g) _ ⟨t, ht⟩

private lemma add_mem_finiteLocus {a b : CInfty K} {t : K} (ha : t ∈ a.finiteLocus)
    (hb : t ∈ b.finiteLocus) : t ∈ (a + b).finiteLocus := by
  have hval := add_apply_of_mem ⟨ha, hb⟩
  lift a t to ℝ using ⟨ha.2, ha.1⟩ with ra
  lift b t to ℝ using ⟨hb.2, hb.1⟩ with rb
  simp [mem_finiteLocus_iff, hval, ← EReal.coe_add]

private lemma mul_mem_finiteLocus {a b : CInfty K} {t : K} (ha : t ∈ a.finiteLocus)
    (hb : t ∈ b.finiteLocus) : t ∈ (a * b).finiteLocus := by
  have hval := mul_apply_of_mem ⟨ha, hb⟩
  lift a t to ℝ using ⟨ha.2, ha.1⟩ with ra
  lift b t to ℝ using ⟨hb.2, hb.1⟩ with rb
  simp [mem_finiteLocus_iff, hval, ← EReal.coe_mul]

private lemma mul_comm_aux (a b : CInfty K) : a * b = b * a :=
  eq_of_eqOn_dense (dense_inter_finiteLocus a b) fun t ⟨ha, hb⟩ ↦ by
    rw [mul_apply_of_mem ⟨ha, hb⟩, mul_apply_of_mem ⟨hb, ha⟩, mul_comm]

private lemma left_distrib_aux (a b c : CInfty K) : a * (b + c) = a * b + a * c := by
  refine eq_of_eqOn_dense (dense_inter3_finiteLocus a b c) fun t ⟨⟨ha, hb⟩, hc⟩ ↦ ?_
  rw [mul_apply_of_mem ⟨ha, add_mem_finiteLocus hb hc⟩,
    add_apply_of_mem ⟨mul_mem_finiteLocus ha hb, mul_mem_finiteLocus ha hc⟩,
    add_apply_of_mem ⟨hb, hc⟩, mul_apply_of_mem ⟨ha, hb⟩, mul_apply_of_mem ⟨ha, hc⟩]
  lift a t to ℝ using ⟨ha.2, ha.1⟩ with ra
  lift b t to ℝ using ⟨hb.2, hb.1⟩ with rb
  lift c t to ℝ using ⟨hc.2, hc.1⟩ with rc
  simp only [← EReal.coe_add, ← EReal.coe_mul, mul_add]

/-- Commutative ring structure on `CInfty K`. -/
noncomputable instance instCommRing : CommRing (CInfty K) where
  zero := 0
  one := 1
  neg := Neg.neg
  add := Add.add
  sub := Sub.sub
  mul := Mul.mul
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  sub_eq_add_neg _ _ := rfl
  add_assoc a b c := by
    refine eq_of_eqOn_dense (dense_inter3_finiteLocus a b c) fun t ⟨⟨ha, hb⟩, hc⟩ ↦ ?_
    rw [add_apply_of_mem ⟨add_mem_finiteLocus ha hb, hc⟩,
      add_apply_of_mem ⟨ha, add_mem_finiteLocus hb hc⟩,
      add_apply_of_mem ⟨ha, hb⟩, add_apply_of_mem ⟨hb, hc⟩]
    lift a t to ℝ using ⟨ha.2, ha.1⟩ with ra
    lift b t to ℝ using ⟨hb.2, hb.1⟩ with rb
    lift c t to ℝ using ⟨hc.2, hc.1⟩ with rc
    simp only [← EReal.coe_add, add_assoc]
  zero_add a := by
    refine eq_of_eqOn_dense a.dense_finiteLocus fun t ha ↦ ?_
    rw [add_apply_of_mem ⟨⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩, ha⟩, zero_apply, zero_add]
  add_zero a := by
    refine eq_of_eqOn_dense a.dense_finiteLocus fun t ha ↦ ?_
    rw [add_apply_of_mem ⟨ha, ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩⟩, zero_apply, add_zero]
  neg_add_cancel a := by
    refine eq_of_eqOn_dense a.dense_finiteLocus fun t ha ↦ ?_
    have hna : t ∈ (-a).finiteLocus :=
      ⟨by simpa [EReal.neg_eq_bot_iff] using ha.2, by simpa [EReal.neg_eq_top_iff] using ha.1⟩
    rw [add_apply_of_mem ⟨hna, ha⟩, neg_apply, zero_apply]
    lift a t to ℝ using ⟨ha.2, ha.1⟩ with ra
    rw [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
  add_comm a b := by
    refine eq_of_eqOn_dense (dense_inter_finiteLocus a b) fun t ⟨ha, hb⟩ ↦ ?_
    rw [add_apply_of_mem ⟨ha, hb⟩, add_apply_of_mem ⟨hb, ha⟩, add_comm]
  mul_assoc a b c := by
    refine eq_of_eqOn_dense (dense_inter3_finiteLocus a b c) fun t ⟨⟨ha, hb⟩, hc⟩ ↦ ?_
    rw [mul_apply_of_mem ⟨mul_mem_finiteLocus ha hb, hc⟩,
      mul_apply_of_mem ⟨ha, mul_mem_finiteLocus hb hc⟩,
      mul_apply_of_mem ⟨ha, hb⟩, mul_apply_of_mem ⟨hb, hc⟩]
    lift a t to ℝ using ⟨ha.2, ha.1⟩ with ra
    lift b t to ℝ using ⟨hb.2, hb.1⟩ with rb
    lift c t to ℝ using ⟨hc.2, hc.1⟩ with rc
    simp only [← EReal.coe_mul, mul_assoc]
  zero_mul a := by
    refine eq_of_eqOn_dense a.dense_finiteLocus fun t ha ↦ ?_
    rw [mul_apply_of_mem ⟨⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩, ha⟩, zero_apply, zero_mul]
  mul_zero a := by
    refine eq_of_eqOn_dense a.dense_finiteLocus fun t ha ↦ ?_
    rw [mul_apply_of_mem ⟨ha, ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩⟩, zero_apply, mul_zero]
  one_mul a := by
    refine eq_of_eqOn_dense a.dense_finiteLocus fun t ha ↦ ?_
    rw [mul_apply_of_mem ⟨⟨EReal.coe_ne_bot (1 : ℝ), EReal.coe_ne_top (1 : ℝ)⟩, ha⟩,
      one_apply, one_mul]
  mul_one a := by
    refine eq_of_eqOn_dense a.dense_finiteLocus fun t ha ↦ ?_
    rw [mul_apply_of_mem ⟨ha, ⟨EReal.coe_ne_bot (1 : ℝ), EReal.coe_ne_top (1 : ℝ)⟩⟩,
      one_apply, mul_one]
  mul_comm a b := by exact mul_comm_aux a b
  left_distrib a b c := by exact left_distrib_aux a b c
  right_distrib a b c := by
    rw [mul_comm_aux (a + b) c, mul_comm_aux a c, mul_comm_aux b c]
    exact left_distrib_aux c a b

/-- Real algebra structure on `CInfty K`, synthesizing `Module ℝ (CInfty K)` without diamonds. -/
noncomputable instance instAlgebraReal : Algebra ℝ (CInfty K) where
  algebraMap :=
    { toFun := constReal
      map_one' := rfl
      map_mul' r s := by
        refine eq_of_eqOn_dense dense_univ fun t _ ↦ ?_
        rw [mul_apply_of_mem ⟨⟨EReal.coe_ne_bot r, EReal.coe_ne_top r⟩,
          ⟨EReal.coe_ne_bot s, EReal.coe_ne_top s⟩⟩,
          constReal_apply, constReal_apply, constReal_apply, EReal.coe_mul]
      map_zero' := rfl
      map_add' r s := by
        refine eq_of_eqOn_dense dense_univ fun t _ ↦ ?_
        rw [add_apply_of_mem ⟨⟨EReal.coe_ne_bot r, EReal.coe_ne_top r⟩,
          ⟨EReal.coe_ne_bot s, EReal.coe_ne_top s⟩⟩,
          constReal_apply, constReal_apply, constReal_apply, EReal.coe_add] }
  commutes' _ f := mul_comm _ f
  smul_def' r f := by
    refine eq_of_eqOn_dense f.dense_finiteLocus fun t hf ↦ ?_
    change (r • f) t = (constReal r * f : CInfty K) t
    rw [smul_apply, mul_apply_of_mem ⟨⟨EReal.coe_ne_bot r, EReal.coe_ne_top r⟩, hf⟩,
      constReal_apply]

/-- Translation monotonicity of addition on `CInfty K`. -/
noncomputable instance instIsOrderedAddMonoid : IsOrderedAddMonoid (CInfty K) where
  add_le_add_left f g hfg h := by
    refine le_of_leOn_dense (dense_inter3_finiteLocus f g h) fun t ⟨⟨hf, hg⟩, hh⟩ ↦ ?_
    rw [add_apply_of_mem ⟨hf, hh⟩, add_apply_of_mem ⟨hg, hh⟩]
    exact add_le_add (hfg t) le_rfl

/-- Nonnegative real scalar multiplication is monotone on `CInfty K`. -/
noncomputable instance instPosSMulMonoReal : PosSMulMono ℝ (CInfty K) where
  smul_le_smul_of_nonneg_left _ hr _ _ hfg t :=
    mul_le_mul_of_nonneg_left (hfg t) (EReal.coe_nonneg.mpr hr)

/-- Ordered real vector space structure on `CInfty K`. -/
noncomputable instance instIsOrderedModuleReal : IsOrderedModule ℝ (CInfty K) where
  smul_le_smul_of_nonneg_right f hf r s hrs := by
    refine le_of_leOn_dense f.dense_finiteLocus fun t ht ↦ ?_
    rw [smul_apply, smul_apply]
    have hft0 : (0 : EReal) ≤ f t := hf t
    lift f t to ℝ using ⟨ht.2, ht.1⟩ with x
    rw [← EReal.coe_mul, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right hrs (EReal.coe_nonneg.mp hft0))

private lemma ereal_coe_min (a b : ℝ) : min (a : EReal) (b : EReal) = ((min a b : ℝ) : EReal) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]

private lemma mul_left_inf_eq_zero_aux {x y z : CInfty K} (hxy : x ⊓ y = 0) (hz : 0 ≤ z) :
    (z * x) ⊓ y = 0 := by
  refine eq_of_eqOn_dense (dense_inter3_finiteLocus z x y) fun t ⟨⟨hzt, hxt⟩, hyt⟩ ↦ ?_
  rw [inf_apply, mul_apply_of_mem ⟨hzt, hxt⟩, zero_apply]
  have hxy_t : x t ⊓ y t = 0 := by simpa using DFunLike.congr_fun hxy t
  have hzt0 : (0 : EReal) ≤ z t := hz t
  lift x t to ℝ using ⟨hxt.2, hxt.1⟩ with rx
  lift y t to ℝ using ⟨hyt.2, hyt.1⟩ with ry
  lift z t to ℝ using ⟨hzt.2, hzt.1⟩ with rz
  have hmin : min rx ry = 0 :=
    EReal.coe_eq_zero.mp (by rwa [← ereal_coe_min rx ry])
  have hres : min (rz * rx) ry = 0 :=
    IsFAlgebra.mul_left_inf_eq_zero hmin (EReal.coe_nonneg.mp hzt0)
  change min ((rz : EReal) * (rx : EReal)) (ry : EReal) = 0
  rw [← EReal.coe_mul, ereal_coe_min, hres, EReal.coe_zero]

/-- `CInfty K` is an $f$-algebra under its extended-real ring and lattice operations. -/
noncomputable instance instIsFAlgebra : IsFAlgebra (CInfty K) where
  mul_nonneg f g hf hg := by
    refine le_of_leOn_dense (dense_inter_finiteLocus f g) fun t ⟨hft, hgt⟩ ↦ ?_
    change (0 : EReal) ≤ (f * g) t
    rw [mul_apply_of_mem ⟨hft, hgt⟩]
    exact EReal.mul_nonneg (hf t) (hg t)
  mul_left_inf_eq_zero _ _ _ hxy hz := mul_left_inf_eq_zero_aux hxy hz
  mul_right_inf_eq_zero x _ z hxy hz := by
    rw [mul_comm x z]; exact mul_left_inf_eq_zero_aux hxy hz

/-- Clopen band restriction agrees with multiplication by `clopenIndicator U`. -/
theorem restrictClopen_eq_mul_clopenIndicator (U : Clopens K) (f : CInfty K) :
    restrictClopen U f = f * clopenIndicator U := by
  refine eq_of_eqOn_dense f.dense_finiteLocus fun t hf ↦ ?_
  have h1b : (1 : EReal) ≠ ⊥ := EReal.coe_ne_bot (1 : ℝ)
  have h1t : (1 : EReal) ≠ ⊤ := EReal.coe_ne_top (1 : ℝ)
  have hcl : t ∈ (clopenIndicator U).finiteLocus := by
    by_cases hU : t ∈ U <;>
      simp [mem_finiteLocus_iff, hU, h1b, h1t, EReal.zero_ne_bot, EReal.zero_ne_top]
  rw [mul_apply_of_mem ⟨hf, hcl⟩]
  by_cases hU : t ∈ U <;> simp [hU]

/-- Every Dedekind complete space `CInfty K` is an Archimedean lattice-ordered group. -/
noncomputable instance instIsArchimedeanLatticeGroup : IsArchimedeanLatticeGroup (CInfty K) where
  eq_zero_of_forall_nsmul_le {x y} hx _ hbound := by
    have hSne : (range fun n : ℕ ↦ n • x).Nonempty := range_nonempty _
    have hSbdd : BddAbove (range fun n : ℕ ↦ n • x) :=
      ⟨y, by rintro _ ⟨n, rfl⟩; exact hbound n⟩
    set s := sSup (range fun n : ℕ ↦ n • x)
    have hs_lub : IsLUB (range fun n : ℕ ↦ n • x) s :=
      ConditionallyCompleteLattice.isLUB_csSup _ hSne hSbdd
    have hs_add : s + x ≤ s := by
      have h_le : ∀ n : ℕ, n • x ≤ s - x := fun n ↦
        le_sub_iff_add_le.mpr (by rw [← succ_nsmul]; exact hs_lub.1 ⟨n + 1, rfl⟩)
      exact add_le_of_le_sub_right (hs_lub.2 (by rintro _ ⟨n, rfl⟩; exact h_le n))
    exact le_antisymm (by simpa using add_le_add_right hs_add (-s)) hx

/-- Lateral completeness of `CInfty K`: every nonempty pairwise disjoint subset `S ⊆ (CInfty K)₊`
admits a least upper bound in `CInfty K`. -/
theorem exists_isLUB_of_pairwise_disjoint {S : Set (CInfty K)} (hS : S.Nonempty)
    (hS_nn : ∀ f ∈ S, 0 ≤ f) (hS_disj : S.Pairwise VectorLattice.Disjoint) :
    ∃ s : CInfty K, IsLUB S s := by
  let w : C(K, EReal) := sSup (CInfty.toContinuousMap '' S)
  obtain ⟨f₀, hf₀⟩ := hS
  have hw_nn : ∀ t : K, 0 ≤ w t := fun t ↦
    (hS_nn f₀ hf₀ t).trans ((le_sSup ⟨f₀, hf₀, rfl⟩ : f₀.toContinuousMap ≤ w) t)
  have hdense : Dense {t : K | w t ≠ ⊥ ∧ w t ≠ ⊤} := by
    rw [dense_iff_inter_open]
    intro O hO_open hO_ne
    by_cases hall : ∀ f ∈ S, ∀ x ∈ O, f x = 0
    · obtain ⟨x₀, hx₀O⟩ := hO_ne
      obtain ⟨V, hx₀V, hVO⟩ := exists_clopen_mem_subset hO_open hx₀O
      have hw_b : w ≤ piecewiseClopen V 0 ⊤ := by
        refine sSup_le ?_; rintro _ ⟨f, hf, rfl⟩ t
        change f t ≤ piecewiseClopen V 0 ⊤ t
        by_cases htV : t ∈ V
        · rw [piecewiseClopen_of_mem V 0 ⊤ htV, hall f hf t (hVO htV)]; rfl
        · rw [piecewiseClopen_of_notMem V 0 ⊤ htV]; exact le_top
      have hx₀_le : w x₀ ≤ 0 := by simpa [hx₀V] using hw_b x₀
      exact ⟨x₀, hx₀O, ((EReal.bot_lt_coe 0).trans_le (hw_nn x₀)).ne',
        (hx₀_le.trans_lt (EReal.coe_lt_top 0)).ne⟩
    · push Not at hall
      obtain ⟨f₁, hf₁S, x₁, hx₁O, hx₁_ne⟩ := hall
      have hx₁_pos : 0 < f₁ x₁ := lt_of_le_of_ne (hS_nn f₁ hf₁S x₁) (Ne.symm hx₁_ne)
      let W₀ : Set K := O ∩ {x : K | 0 < f₁ x}
      have hW₀_open : IsOpen W₀ :=
        hO_open.inter (isOpen_Ioi.preimage f₁.toContinuousMap.continuous)
      obtain ⟨x₂, hx₂W₀, hx₂fin⟩ :=
        f₁.dense_finiteLocus.inter_open_nonempty W₀ hW₀_open ⟨x₁, hx₁O, hx₁_pos⟩
      obtain ⟨V, hx₂V, hVW₁⟩ :=
        exists_clopen_mem_subset (hW₀_open.inter f₁.isOpen_finiteLocus) ⟨hx₂W₀, hx₂fin⟩
      have hw_b : w ≤ piecewiseClopen V f₁.toContinuousMap ⊤ := by
        refine sSup_le ?_; rintro _ ⟨g, hgS, rfl⟩ t
        change g t ≤ piecewiseClopen V f₁.toContinuousMap ⊤ t
        by_cases htV : t ∈ V
        · rw [piecewiseClopen_of_mem V f₁.toContinuousMap ⊤ htV, toContinuousMap_apply]
          rcases eq_or_ne g f₁ with rfl | hgf₁
          · exact le_rfl
          · have hdisj : f₁ ⊓ g = 0 :=
              (disjoint_iff_of_nonneg (hS_nn f₁ hf₁S) (hS_nn g hgS)).mp
                (hS_disj hf₁S hgS hgf₁.symm)
            have hinf_t : f₁ t ⊓ g t = 0 := by simpa using DFunLike.congr_fun hdisj t
            have hf₁_pos : 0 < f₁ t := (hVW₁ htV).1.2
            rcases min_eq_iff.mp hinf_t with ⟨hf₁0, _⟩ | ⟨hg0, _⟩
            · exact (hf₁_pos.ne' hf₁0).elim
            · rw [hg0]; exact hf₁_pos.le
        · rw [piecewiseClopen_of_notMem V f₁.toContinuousMap ⊤ htV]; exact le_top
      have hx₂_le : w x₂ ≤ f₁ x₂ := by
        simpa [piecewiseClopen_of_mem V f₁.toContinuousMap ⊤ hx₂V] using hw_b x₂
      exact ⟨x₂, hx₂W₀.1, ((EReal.bot_lt_coe 0).trans_le (hw_nn x₂)).ne',
        (hx₂_le.trans_lt (lt_top_iff_ne_top.mpr hx₂fin.2)).ne⟩
  let s : CInfty K := ⟨w, hdense⟩
  refine ⟨s, ?_, ?_⟩
  · intro f hf; change f.toContinuousMap ≤ w; exact le_sSup ⟨f, hf, rfl⟩
  · intro u hu; change w ≤ u.toContinuousMap; refine sSup_le ?_; rintro _ ⟨f, hf, rfl⟩; exact hu hf

end Stonean

end CInfty

/-! ### Order-Dense Riesz Representations & Dedekind-Complete Ideal Property -/

section OrderDenseRieszRep

variable {K X : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [Lattice X] [Module ℝ X]

/-- A linear map `ι : X →ₗ[ℝ] CInfty K` is an *order-dense Riesz representation* if `ι` is an
injective Riesz homomorphism whose image is order dense in `CInfty K` (`0 < g` implies the
existence of `x : X` with `0 < ι x ≤ g`). -/
def IsOrderDenseRieszRep (ι : X →ₗ[ℝ] CInfty K) : Prop :=
  Function.Injective ι ∧ (∀ x y : X, ι (x ⊔ y) = ι x ⊔ ι y) ∧
    ∀ g : CInfty K, 0 < g → ∃ x : X, 0 < ι x ∧ ι x ≤ g

/-- Definitional unfolding of `IsOrderDenseRieszRep`. -/
lemma isOrderDenseRieszRep_def (ι : X →ₗ[ℝ] CInfty K) :
    IsOrderDenseRieszRep ι ↔
      Function.Injective ι ∧ (∀ x y : X, ι (x ⊔ y) = ι x ⊔ ι y) ∧
        ∀ g : CInfty K, 0 < g → ∃ x : X, 0 < ι x ∧ ι x ≤ g :=
  Iff.rfl

/-- Equivalence characterization of `IsOrderDenseRieszRep`. -/
@[simp, grind =]
lemma isOrderDenseRieszRep_iff {ι : X →ₗ[ℝ] CInfty K} :
    IsOrderDenseRieszRep ι ↔
      Function.Injective ι ∧ (∀ x y : X, ι (x ⊔ y) = ι x ⊔ ι y) ∧
        ∀ g : CInfty K, 0 < g → ∃ x : X, 0 < ι x ∧ ι x ≤ g :=
  Iff.rfl

/-- The identity map `LinearMap.id : CInfty K →ₗ[ℝ] CInfty K` is an order-dense Riesz
representation. -/
theorem isOrderDenseRieszRep_id :
    IsOrderDenseRieszRep (LinearMap.id : CInfty K →ₗ[ℝ] CInfty K) :=
  ⟨Function.injective_id, fun _ _ ↦ rfl, fun g hg ↦ ⟨g, hg, le_rfl⟩⟩

namespace IsOrderDenseRieszRep

/-- Injectivity of an order-dense Riesz representation. -/
theorem injective {ι : X →ₗ[ℝ] CInfty K} (hι : IsOrderDenseRieszRep ι) :
    Function.Injective ι := hι.1

/-- Preservation of binary suprema by an order-dense Riesz representation. -/
theorem map_sup {ι : X →ₗ[ℝ] CInfty K} (hι : IsOrderDenseRieszRep ι) (x y : X) :
    ι (x ⊔ y) = ι x ⊔ ι y := hι.2.1 x y

/-- Order density of `ι`: every strictly positive element of `CInfty K` dominates a strictly
positive element in the image of `ι`. -/
theorem exists_pos_le {ι : X →ₗ[ℝ] CInfty K} (hι : IsOrderDenseRieszRep ι) {g : CInfty K}
    (hg : 0 < g) : ∃ x : X, 0 < ι x ∧ ι x ≤ g := hι.2.2 g hg

/-- An order-dense Riesz representation preserves and reflects `≤`. -/
theorem le_iff {ι : X →ₗ[ℝ] CInfty K} (hι : IsOrderDenseRieszRep ι) {x y : X} :
    ι x ≤ ι y ↔ x ≤ y := by
  rw [← sup_eq_right, ← hι.map_sup, hι.injective.eq_iff, sup_eq_right]

/-- An order-dense Riesz representation preserves and reflects `<`. -/
theorem lt_iff {ι : X →ₗ[ℝ] CInfty K} (hι : IsOrderDenseRieszRep ι) {x y : X} :
    ι x < ι y ↔ x < y := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hι.le_iff, hι.injective.ne_iff]

/-- Preservation of binary infima by an order-dense Riesz representation. -/
theorem map_inf {ι : X →ₗ[ℝ] CInfty K} (hι : IsOrderDenseRieszRep ι) (x y : X) :
    ι (x ⊓ y) = ι x ⊓ ι y := by
  have hneg_le : ∀ {a b : X}, -b ≤ -a ↔ a ≤ b := fun {a b} ↦ by
    rw [← hι.le_iff, map_neg, map_neg, neg_le_neg_iff, hι.le_iff]
  have hinf : x ⊓ y = -(-x ⊔ -y) := by
    apply le_antisymm
    · refine hneg_le.mp ?_; rw [neg_neg]
      exact sup_le (hneg_le.mpr inf_le_left) (hneg_le.mpr inf_le_right)
    · refine le_inf ?_ ?_
      · exact hneg_le.mp (by rw [neg_neg]; exact le_sup_left)
      · exact hneg_le.mp (by rw [neg_neg]; exact le_sup_right)
  have hcin : ∀ a b : CInfty K, -(-a ⊔ -b) = a ⊓ b := fun a b ↦
    le_antisymm (le_inf (neg_le.mp le_sup_left) (neg_le.mp le_sup_right))
      (le_neg.mpr (sup_le (neg_le_neg inf_le_left) (neg_le_neg inf_le_right)))
  rw [hinf, map_neg, hι.map_sup, map_neg, map_neg, hcin]

/-- Preservation of the lattice modulus `|x| = x ⊔ -x` by an order-dense Riesz representation. -/
theorem map_abs {ι : X →ₗ[ℝ] CInfty K} (hι : IsOrderDenseRieszRep ι) (x : X) :
    ι |x| = |ι x| := by
  change ι (x ⊔ -x) = ι x ⊔ -ι x; rw [hι.map_sup, map_neg]

/-- Regularity of an order-dense Riesz representation: `ι` preserves all existing least upper
bounds (`IsLUB S x` in `X` implies `IsLUB (ι '' S) (ι x)` in `CInfty K`). -/
theorem isLUB_image {ι : X →ₗ[ℝ] CInfty K} (hι : IsOrderDenseRieszRep ι) {S : Set X} {x : X}
    (hx : IsLUB S x) : IsLUB (ι '' S) (ι x) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact hι.le_iff.mpr (hx.1 hs)
  · by_contra hnot
    have hpos_ne : (ι x - b)⁺ ≠ 0 := fun hzero ↦
      hnot (sub_nonpos.mp ((le_posPart (ι x - b)).trans_eq hzero))
    obtain ⟨d, hd_pos, hd_le⟩ :=
      hι.exists_pos_le (lt_of_le_of_ne (posPart_nonneg (ι x - b)) hpos_ne.symm)
    have hpos_eq : (ι x - b)⁺ = ι x - (ι x ⊓ b) :=
      le_antisymm (sup_le (sub_le_sub_left inf_le_right _) (sub_nonneg.mpr inf_le_left))
        (sub_le_comm.mp (le_inf (sub_le_self _ le_sup_right) (sub_le_comm.mp le_sup_left)))
    have hinf_le : ι x ⊓ b ≤ ι (x - d) := by
      rw [map_sub]; exact le_sub_comm.mp (hd_le.trans_eq hpos_eq)
    have hx_le : x ≤ x - d := hx.2 fun s hs ↦ hι.le_iff.mp <|
      (le_inf (hι.le_iff.mpr (hx.1 hs)) (hb ⟨s, hs, rfl⟩)).trans hinf_le
    have hι_le : ι x + ι d ≤ ι x :=
      le_sub_iff_add_le.mp (by simpa [map_sub] using hι.le_iff.mpr hx_le)
    exact hd_pos.not_ge (by simpa using add_le_add (le_refl (-ι x)) hι_le)

/-- Dual regularity of an order-dense Riesz representation: `ι` preserves all existing greatest
lower bounds (`IsGLB S x` in `X` implies `IsGLB (ι '' S) (ι x)` in `CInfty K`). -/
theorem isGLB_image {ι : X →ₗ[ℝ] CInfty K} (hι : IsOrderDenseRieszRep ι) {S : Set X} {x : X}
    (hx : IsGLB S x) : IsGLB (ι '' S) (ι x) := by
  have hneg_le : ∀ {a b : X}, -b ≤ -a ↔ a ≤ b := fun {a b} ↦ by
    rw [← hι.le_iff, map_neg, map_neg, neg_le_neg_iff, hι.le_iff]
  have hneg_lub : IsLUB (Neg.neg '' S) (-x) := by
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨s, hs, rfl⟩; exact hneg_le.mpr (hx.1 hs)
    · have hlb : -b ∈ lowerBounds S := fun s hs ↦ by
        simpa using hneg_le.mpr (hb ⟨s, hs, rfl⟩)
      simpa using hneg_le.mpr (hx.2 hlb)
  have himg := hι.isLUB_image hneg_lub
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact hι.le_iff.mpr (hx.1 hs)
  · have hub : -b ∈ upperBounds (ι '' (Neg.neg '' S)) := by
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩; rw [map_neg]; exact neg_le_neg (hb ⟨s, hs, rfl⟩)
    have hle := himg.2 hub; rw [map_neg] at hle; exact neg_le_neg_iff.mp hle

end IsOrderDenseRieszRep

end OrderDenseRieszRep

section DedekindCompleteIdeal

variable {K X : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [ConditionallyCompleteLattice X] [Module ℝ X]

namespace IsOrderDenseRieszRep

/-- Order-convexity of a Dedekind complete vector lattice represented order-densely in `CInfty K`:
if `ι f ≤ u` and `u ≤ ι g` in `CInfty K`, then `u` lies in the image of `ι`. -/
theorem exists_eq_of_le_of_le {ι : X →ₗ[ℝ] CInfty K} (hι : IsOrderDenseRieszRep ι) {f g : X}
    {u : CInfty K} (hfu : ι f ≤ u) (hug : u ≤ ι g) : ∃ y : X, ι y = u := by
  let S : Set X := {z : X | ι z ≤ u}
  have hy_lub : IsLUB S (sSup S) :=
    ConditionallyCompleteLattice.isLUB_csSup S ⟨f, hfu⟩
      ⟨g, fun z hz ↦ hι.le_iff.mp (hz.trans hug)⟩
  set y : X := sSup S
  have hιy_le : ι y ≤ u := (hι.isLUB_image hy_lub).2 (by rintro _ ⟨z, hz, rfl⟩; exact hz)
  refine ⟨y, le_antisymm hιy_le ?_⟩
  by_contra hnot
  have hv_ne : u - ι y ≠ 0 := fun h0 ↦ hnot (sub_eq_zero.mp h0).le
  obtain ⟨d, hd_pos, hd_le⟩ :=
    hι.exists_pos_le (lt_of_le_of_ne (sub_nonneg.mpr hιy_le) hv_ne.symm)
  have hyd_mem : y + d ∈ S := by
    change ι (y + d) ≤ u; rw [map_add]
    exact (add_le_add le_rfl hd_le).trans_eq (by abel)
  have hle : ι y + ι d ≤ ι y := by simpa [map_add] using hι.le_iff.mpr (hy_lub.1 hyd_mem)
  exact hd_pos.not_ge (by simpa using add_le_add (le_refl (-ι y)) hle)

/-- Ideal property of a Dedekind complete vector lattice represented order-densely in `CInfty K`:
if `|u| ≤ |ι x|` in `CInfty K`, then `u` lies in the image of `ι`. -/
theorem exists_eq_of_abs_le {ι : X →ₗ[ℝ] CInfty K} (hι : IsOrderDenseRieszRep ι) {x : X}
    {u : CInfty K} (hu : |u| ≤ |ι x|) : ∃ y : X, ι y = u :=
  hι.exists_eq_of_le_of_le
    (by rw [map_neg, hι.map_abs]; exact (neg_le_neg hu).trans (neg_le.mp (neg_le_abs u)))
    (by rw [hι.map_abs]; exact (le_abs_self u).trans hu)

end IsOrderDenseRieszRep

end DedekindCompleteIdeal

end Papers.arxiv_2306_06248
