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

public import PaperLib.Topology.Compactification.GleasonCover.Basic
public import Papers.arxiv_2306_06248.BandAlgebra
public import Papers.arxiv_2306_06248.SupCompletion

import Mathlib.Order.Zorn
import Papers.arxiv_2306_06248.Uniqueness

/-!
# Maeda–Ogasawara Representation, Weak Units, and Unconditional Sup-Completion Existence

Weak order units, the Maeda–Ogasawara functional representation theorem into $C^\infty(K)$ under
standard Lean axioms, and unconditional existence of the sup-completion for every Dedekind complete
vector lattice, following Polavarapu–Troitsky (*A representation of sup-completion*,
`arXiv:2306.06248`):

1. **Weak order units (`IsWeakUnit`)**: characterizations via binary infima, principal bands, and
   open-dense positivity in $C^\infty(K)$, plus `CInfty.isWeakUnit_one`.
2. **Archimedean bridge (`isArchimedeanLatticeGroup_of_conditionallyCompleteLattice`)**: every
   Dedekind complete lattice-ordered abelian group is Archimedean.
3. **Maeda–Ogasawara representation (`MaedaOgasawaraSpace`, `maedaOgasawaraRepOfWeakUnit`,
   `maedaOgasawaraRep`)**: Stonean spectrum `StoneSpectrum (Band X)`, normalized weak-unit
   representation mapping $e \mapsto \mathbb{1}$, general representation glued across a Zorn-maximal
   pairwise disjoint system via `extendOfDense`, and Azouzi's weak-unit supremum proposition
   $u = \sup_n (n e \wedge u)$.
4. **Unconditional existence of sup-completion (`canonicalSupCompletion`,
   `exists_supCompletion`)**: every Dedekind complete vector lattice admits a sup-completion.

## Main declarations

- `Papers.«arxiv-2306.06248».IsWeakUnit`, `Papers.«arxiv-2306.06248».isWeakUnit_iff_inf_eq_zero`,
  `Papers.«arxiv-2306.06248».isWeakUnit_iff_forall_pos_inf_pos`,
  `Papers.«arxiv-2306.06248».isWeakUnit_iff_principalBand_eq_top`,
  `Papers.«arxiv-2306.06248».CInfty.isWeakUnit_one`,
  `Papers.«arxiv-2306.06248».OrderDenseRieszRep.dense_pos_of_isWeakUnit`
- `Papers.«arxiv-2306.06248».isArchimedeanLatticeGroup_of_conditionallyCompleteLattice`
- `Papers.«arxiv-2306.06248».MaedaOgasawaraSpace`,
  `Papers.«arxiv-2306.06248».maedaOgasawaraRepOfWeakUnit`,
  `Papers.«arxiv-2306.06248».maedaOgasawaraRepOfWeakUnit_unit`,
  `Papers.«arxiv-2306.06248».maedaOgasawaraRep`,
  `Papers.«arxiv-2306.06248».exists_orderDenseRieszRep`,
  `Papers.«arxiv-2306.06248».exists_orderDenseRieszRep_of_isWeakUnit`
- `Papers.«arxiv-2306.06248».IsSupCompletion.isLUB_nsmul_weakUnit_inf`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.isLUB_nsmul_weakUnit_inf`,
  `Papers.«arxiv-2306.06248».canonicalSupCompletion`,
  `Papers.«arxiv-2306.06248».canonicalSupCompletionEquiv`,
  `Papers.«arxiv-2306.06248».exists_supCompletion`

## Source correspondence

- Section 1 (`main.tex`, lines 142–145, 202–204) and Section 4
  (lines 522–524, 541–554): Maeda–Ogasawara representation in $C^\infty(K)$, weak-unit
  normalization $e = \mathbb{1}$, Azouzi's proposition $u = \sup_n (n e \wedge u)$, and existence of
  the sup-completion for every Dedekind complete vector lattice.
-/

public section

namespace Papers.arxiv_2306_06248

open Set TopologicalSpace VectorLattice
open scoped NNReal Topology Papers.arxiv_2306_06248

universe u

private lemma abs_eq_zero_iff {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    {x : X} : |x| = 0 ↔ x = 0 :=
  ⟨fun h ↦ le_antisymm ((le_abs_self x).trans_eq h)
    (neg_nonpos.mp ((neg_le_abs x).trans_eq h)), by rintro rfl; exact abs_zero⟩

/-! ### 1. Weak Order Units (`IsWeakUnit`) -/

section WeakUnits

/-- An element `e` of a lattice-ordered abelian group `X` is a *weak order unit* if `0 ≤ e` and
`x ⊥ e` implies `x = 0`. -/
def IsWeakUnit {X : Type*} [AddCommGroup X] [Lattice X] (e : X) : Prop :=
  0 ≤ e ∧ ∀ x : X, VectorLattice.Disjoint x e → x = 0

/-- Definitional unfolding of `IsWeakUnit`. -/
lemma isWeakUnit_def {X : Type*} [AddCommGroup X] [Lattice X] (e : X) :
    IsWeakUnit e ↔ 0 ≤ e ∧ ∀ x : X, VectorLattice.Disjoint x e → x = 0 := Iff.rfl

/-- Equivalence characterization of `IsWeakUnit`. -/
@[simp, grind =] lemma isWeakUnit_iff {X : Type*} [AddCommGroup X] [Lattice X] {e : X} :
    IsWeakUnit e ↔ 0 ≤ e ∧ ∀ x : X, VectorLattice.Disjoint x e → x = 0 := Iff.rfl

section OrderedGroup
variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]

/-- Positive-cone infimum characterization of weak units: `e` is a weak unit iff `0 ≤ e` and
`x ⊓ e = 0` implies `x = 0` for all `0 ≤ x`. -/
theorem isWeakUnit_iff_inf_eq_zero {e : X} :
    IsWeakUnit e ↔ 0 ≤ e ∧ ∀ x : X, 0 ≤ x → x ⊓ e = 0 → x = 0 :=
  ⟨fun ⟨he0, he⟩ ↦ ⟨he0, fun x hx hinf ↦
      he x ((VectorLattice.disjoint_iff_of_nonneg hx he0).mpr hinf)⟩,
   fun ⟨he0, he⟩ ↦ ⟨he0, fun x hx ↦ abs_eq_zero_iff.mp
      (he |x| (abs_nonneg x) (by rwa [← abs_of_nonneg he0]))⟩⟩

/-- Strict-positivity characterization of weak units: `e` is a weak unit iff `0 ≤ e` and
`0 < x ⊓ e` for every `0 < x`. -/
theorem isWeakUnit_iff_forall_pos_inf_pos {e : X} :
    IsWeakUnit e ↔ 0 ≤ e ∧ ∀ x : X, 0 < x → 0 < x ⊓ e := by
  rw [isWeakUnit_iff_inf_eq_zero]
  refine ⟨fun ⟨he0, he⟩ ↦ ⟨he0, fun x hx ↦ lt_of_le_of_ne (le_inf hx.le he0)
      fun h0 ↦ hx.ne' (he x hx.le h0.symm)⟩,
    fun ⟨he0, he⟩ ↦ ⟨he0, fun x hx h0 ↦ by
      by_contra hx0; exact (he x (lt_of_le_of_ne hx (Ne.symm hx0))).ne' h0⟩⟩

/-- Every weak unit in a nontrivial lattice-ordered abelian group is strictly positive. -/
theorem IsWeakUnit.pos [Nontrivial X] {e : X} (he : IsWeakUnit e) : 0 < e := by
  refine lt_of_le_of_ne he.1 fun h0 ↦ ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact hx (he.2 x (h0 ▸ VectorLattice.disjoint_zero_right x))
end OrderedGroup

section ArchimedeanPrincipal
variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [Module ℝ X] [PosSMulMono ℝ X] [IsArchimedeanLatticeGroup X]

/-- In an Archimedean real vector lattice, `e` is a weak unit iff `0 ≤ e` and
`Band.principal e = ⊤`. -/
theorem isWeakUnit_iff_principal_eq_top {e : X} :
    IsWeakUnit e ↔ 0 ≤ e ∧ Band.principal e = ⊤ := by
  rw [isWeakUnit_iff, ← compl_eq_bot]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ Band.mem_bot.mpr
      (h x (Band.principal_le_compl_principal_iff.mp (Band.principal_le_iff.mpr hx))),
    fun h x hx ↦ by
      have hm := Band.principal_le_iff.mp (Band.principal_le_compl_principal_iff.mpr hx)
      rwa [h, Band.mem_bot] at hm⟩

/-- In an Archimedean real vector lattice, `e` is a weak unit iff `0 ≤ e` and
`VectorLattice.principalBand e = ⊤`. -/
theorem isWeakUnit_iff_principalBand_eq_top {e : X} :
    IsWeakUnit e ↔ 0 ≤ e ∧ VectorLattice.principalBand e = ⊤ :=
  isWeakUnit_iff_principal_eq_top.trans
    (and_congr_right fun _ ↦ ⟨congrArg Band.toSubmodule, fun h ↦ Band.ext h⟩)
end ArchimedeanPrincipal

namespace CInfty

/-- The constant-one function `1 : CInfty K` is a weak order unit on every extremally disconnected
compact Hausdorff space `K`. -/
theorem isWeakUnit_one {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [ExtremallyDisconnected K] : IsWeakUnit (1 : CInfty K) := by
  rw [isWeakUnit_iff_inf_eq_zero]
  refine ⟨fun _ ↦ zero_le_one, fun f _ hinf ↦ ?_⟩
  ext t
  rcases min_eq_iff.mp (by simpa using DFunLike.congr_fun hinf t : min (f t) 1 = 0) with
    ⟨hf0, _⟩ | ⟨h10, _⟩
  · exact hf0
  · exact (one_ne_zero h10).elim

end CInfty

namespace OrderDenseRieszRep
section WeakUnit
variable {K X : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]

private lemma exists_clopen_subset_of_isOpen {O : Set K} (hOo : IsOpen O) {t : K} (ht : t ∈ O) :
    ∃ U : Clopens K, t ∈ U ∧ (U : Set K) ⊆ O := by
  obtain ⟨F, hF_nhds, hF_closed, hFO⟩ := exists_mem_nhds_isClosed_subset (hOo.mem_nhds ht)
  exact ⟨⟨closure (interior F), isClosed_closure,
      ExtremallyDisconnected.open_closure _ isOpen_interior⟩,
    subset_closure (mem_interior_iff_mem_nhds.mpr hF_nhds),
    (closure_mono interior_subset).trans (hF_closed.closure_eq.subset.trans hFO)⟩

/-- Under any order-dense Riesz representation `ρ : OrderDenseRieszRep K X`, the image `ρ e` of a
weak unit `e : X` is strictly positive on an open dense subset of `K`. -/
theorem dense_pos_of_isWeakUnit (ρ : OrderDenseRieszRep K X) {e : X} (he : IsWeakUnit e) :
    Dense {t : K | 0 < ρ e t} := by
  rw [dense_iff_inter_open]
  intro O hOo ⟨t₀, ht₀O⟩
  obtain ⟨U, ht₀U, hUO⟩ := exists_clopen_subset_of_isOpen hOo ht₀O
  have hcl_pos : 0 < CInfty.clopenIndicator U :=
    lt_of_le_of_ne (fun t ↦ by by_cases ht : t ∈ U <;> simp [ht]) fun h0 ↦ by
      have h1 := DFunLike.congr_fun h0 t₀; simp [ht₀U] at h1
  obtain ⟨x, hx_pos, hx_le⟩ := ρ.exists_pos_le hcl_pos
  have hxe_pos : 0 < ρ x ⊓ ρ e := by
    rw [← ρ.map_inf, ← map_zero ρ, ρ.lt_iff]
    exact (isWeakUnit_iff_forall_pos_inf_pos.mp he).2 x (by rwa [← map_zero ρ, ρ.lt_iff] at hx_pos)
  have hex_t₁ : ∃ t₁ : K, 0 < (ρ x ⊓ ρ e) t₁ := by by_contra! hall; exact hxe_pos.not_ge hall
  obtain ⟨t₁, ht₁⟩ := hex_t₁
  rw [CInfty.inf_apply, lt_inf_iff] at ht₁
  have ht₁U : t₁ ∈ U := by
    by_contra hnot
    exact ht₁.1.not_ge ((hx_le t₁).trans_eq (CInfty.clopenIndicator_of_notMem U hnot))
  exact ⟨t₁, hUO ht₁U, ht₁.2⟩

/-- Under any order-dense Riesz representation `ρ`, the locus `{t | 0 < ρ e t ∧ ρ e t < ⊤}` is
dense in `K` for every weak unit `e : X`. -/
theorem dense_pos_lt_top_of_isWeakUnit (ρ : OrderDenseRieszRep K X) {e : X} (he : IsWeakUnit e) :
    Dense {t : K | 0 < ρ e t ∧ ρ e t < ⊤} := by
  have hsub : {t : K | 0 < ρ e t} ∩ (ρ e).finiteLocus ⊆ {t : K | 0 < ρ e t ∧ ρ e t < ⊤} :=
    fun _ ⟨ht_pos, ht_fin⟩ ↦
      ⟨ht_pos, lt_top_iff_ne_top.mpr (CInfty.mem_finiteLocus_iff.mp ht_fin).2⟩
  exact Dense.mono hsub
    ((ρ.dense_pos_of_isWeakUnit he).inter_of_isOpen_left (ρ e).dense_finiteLocus
      (isOpen_Ioi.preimage (ρ e).toContinuousMap.continuous))
end WeakUnit
end OrderDenseRieszRep
end WeakUnits

/-! ### 3. Archimedean Bridge for Dedekind Complete Vector Lattices -/

/-- Every Dedekind complete (`ConditionallyCompleteLattice`) lattice-ordered abelian group is
Archimedean (`IsArchimedeanLatticeGroup`). -/
theorem isArchimedeanLatticeGroup_of_conditionallyCompleteLattice (X : Type*)
    [AddCommGroup X] [ConditionallyCompleteLattice X] [IsOrderedAddMonoid X] :
    IsArchimedeanLatticeGroup X where
  eq_zero_of_forall_nsmul_le {x y} hx _ hbound := by
    set s := sSup (range fun n : ℕ ↦ n • x)
    have hs_lub : IsLUB (range fun n : ℕ ↦ n • x) s :=
      ConditionallyCompleteLattice.isLUB_csSup _ (range_nonempty _)
        ⟨y, by rintro _ ⟨n, rfl⟩; exact hbound n⟩
    have hs_add : s + x ≤ s := add_le_of_le_sub_right <| hs_lub.2 <| by
      rintro _ ⟨n, rfl⟩
      exact le_sub_iff_add_le.mpr (by rw [← succ_nsmul]; exact hs_lub.1 ⟨n + 1, rfl⟩)
    exact le_antisymm (by simpa using add_le_add_right hs_add (-s)) hx

/-! ### 4. Maeda–Ogasawara Representation Theorem -/

/-- The **Maeda–Ogasawara Stonean spectrum**
$\Omega(X) = \mathrm{Spec}_{\mathrm{B}}(\mathrm{Band}(X))$ of an Archimedean real vector lattice
`X`, which is an extremally disconnected compact Hausdorff space. -/
abbrev MaedaOgasawaraSpace (X : Type*)
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [IsOrderedModule ℝ X]
    [IsArchimedeanLatticeGroup X] : Type _ :=
  StoneSpectrum (Band X)

section MaedaOgasawara
variable {X : Type u} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [Module ℝ X] [IsOrderedModule ℝ X] [IsArchimedeanLatticeGroup X]

private lemma ereal_neg_lt_iff {a b : EReal} : -a < b ↔ -b < a := by
  have h1 : -a ≤ b ↔ -b ≤ a := by rw [← EReal.neg_le_neg_iff, neg_neg]
  have h2 : b ≤ -a ↔ a ≤ -b := by rw [← EReal.neg_le_neg_iff, neg_neg]
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, h1, h2]

private lemma ereal_neg_lt_top_iff {a : EReal} : -a < ⊤ ↔ ⊥ < a := by
  rw [ereal_neg_lt_iff, EReal.neg_top]

private lemma ereal_eq_of_forall_lt_coe_iff {a b : EReal}
    (h : ∀ r : ℝ, a < (r : EReal) ↔ b < (r : EReal)) : a = b := by
  refine le_antisymm ?_ ?_ <;> by_contra! hlt
  · obtain ⟨r, hbr, hra⟩ := EReal.exists_between_coe_real hlt
    exact hra.not_ge ((h r).mpr hbr).le
  · obtain ⟨r, har, hrb⟩ := EReal.exists_between_coe_real hlt
    exact hrb.not_ge ((h r).mp har).le

private lemma cinfty_eq_of_eqOn_dense {K : Type*} [TopologicalSpace K] {f g : CInfty K}
    {U : Set K} (hU : Dense U) (hfg : ∀ t ∈ U, f t = g t) : f = g :=
  CInfty.ext <| DFunLike.coe_injective <|
    Continuous.ext_on hU f.toContinuousMap.continuous g.toContinuousMap.continuous hfg

private lemma cinfty_le_of_leOn_dense {K : Type*} [TopologicalSpace K] {f g : CInfty K}
    {U : Set K} (hU : Dense U) (hfg : ∀ t ∈ U, f t ≤ g t) : f ≤ g := fun t ↦
  closure_minimal (fun x hx ↦ hfg x hx)
    (isClosed_le f.toContinuousMap.continuous g.toContinuousMap.continuous) (hU t)

/-! #### Unified Local Spectral Evaluation `spectralVal` -/

private noncomputable def spectralVal (e x : X) (U : MaedaOgasawaraSpace X) : EReal :=
  sInf {(r : EReal) | (r : ℝ) (_ : Band.principal (r • e - x)⁺ ∈ U)}

omit [IsArchimedeanLatticeGroup X] in
private lemma principal_posPart_sub_mono {e : X} (he : 0 ≤ e) (x : X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    Band.principal (r₁ • e - x)⁺ ≤ Band.principal (r₂ • e - x)⁺ := by
  have habs : |(r₁ • e - x)⁺| ≤ |(r₂ • e - x)⁺| := by
    rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (posPart_nonneg _)]
    exact sup_le_sup_right (sub_le_sub_right (smul_le_smul_of_nonneg_right hr he) x) 0
  exact Band.principal_mono_of_abs_le habs

omit [IsOrderedModule ℝ X] [IsArchimedeanLatticeGroup X] in
private lemma disjoint_cut_posParts (e x : X) (r : ℝ) :
    VectorLattice.Disjoint (r • e - x)⁺ (x - r • e)⁺ := by
  rw [show x - r • e = -(r • e - x) by abel, posPart_neg]
  exact VectorLattice.disjoint_posPart_negPart (r • e - x)

private lemma spectralVal_lt_iff (e x : X) (U : MaedaOgasawaraSpace X) (a : EReal) :
    spectralVal e x U < a ↔ ∃ r : ℝ, (r : EReal) < a ∧ Band.principal (r • e - x)⁺ ∈ U := by
  rw [spectralVal, sInf_lt_iff]
  exact ⟨by rintro ⟨_, ⟨r, hrU, rfl⟩, hra⟩; exact ⟨r, hra, hrU⟩,
    fun ⟨r, hra, hrU⟩ ↦ ⟨(r : EReal), ⟨r, hrU, rfl⟩, hra⟩⟩

private lemma le_spectralVal_of_mem {e : X} (he : 0 ≤ e) {x : X} {U : MaedaOgasawaraSpace X}
    {r : ℝ} (hrU : Band.principal (x - r • e)⁺ ∈ U) :
    (r : EReal) ≤ spectralVal e x U := by
  refine le_sInf ?_; rintro _ ⟨s, hsU, rfl⟩; rw [EReal.coe_le_coe_iff]; by_contra! hsr
  have hr_mem := U.mem_of_le (principal_posPart_sub_mono he x hsr.le) hsU
  exact U.bot_notMem ((Band.disjoint_iff_principal_inf_eq_bot.mp (disjoint_cut_posParts e x r)) ▸
    StoneSpectrum.inf_mem_iff.mpr ⟨hr_mem, hrU⟩)

private lemma principal_le_sup_cut {e : X} (he : 0 ≤ e) (x : X) {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    Band.principal e ≤ Band.principal (r₂ • e - x)⁺ ⊔ Band.principal (x - r₁ • e)⁺ := by
  set B := Band.principal (r₂ • e - x)⁺ ⊔ Band.principal (x - r₁ • e)⁺
  have hpos : 0 < r₂ - r₁ := sub_pos.mpr hr
  have hle : (r₂ - r₁) • e ≤ (r₂ • e - x)⁺ + (x - r₁ • e)⁺ :=
    calc (r₂ - r₁) • e = ((r₂ - r₁) • e)⁺ := (posPart_eq_self.mpr (smul_nonneg hpos.le he)).symm
      _ = ((r₂ • e - x) + (x - r₁ • e))⁺ := by rw [sub_smul]; congr 1; abel
      _ ≤ (r₂ • e - x)⁺ + (x - r₁ • e)⁺ := VectorLattice.posPart_add_le _ _
  rw [← Band.principal_smul_of_ne_zero hpos.ne' e, Band.principal_le_iff]
  exact B.isBand.isOrderIdeal.mem_of_nonneg_of_le (smul_nonneg hpos.le he) hle
    (B.toSubmodule.add_mem ((le_sup_left : Band.principal _ ≤ B) (Band.mem_principal_self _))
      ((le_sup_right : Band.principal _ ≤ B) (Band.mem_principal_self _)))

private lemma lt_spectralVal_iff {e : X} (he : 0 ≤ e) (x : X) {U : MaedaOgasawaraSpace X}
    (hU : Band.principal e ∈ U) (a : EReal) :
    a < spectralVal e x U ↔ ∃ r : ℝ, a < (r : EReal) ∧ Band.principal (x - r • e)⁺ ∈ U := by
  refine ⟨fun hlt ↦ ?_, fun ⟨r, har, hrU⟩ ↦ har.trans_le (le_spectralVal_of_mem he hrU)⟩
  obtain ⟨r₁, har₁, hr₁v⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨r₂, hr₁₂, hr₂v⟩ := EReal.exists_between_coe_real hr₁v
  have hor := StoneSpectrum.sup_mem_iff.mp
    (U.mem_of_le (principal_le_sup_cut he x (EReal.coe_lt_coe_iff.mp hr₁₂)) hU)
  exact ⟨r₁, har₁, hor.resolve_left fun hm ↦ hr₂v.not_ge (sInf_le ⟨r₂, hm, rfl⟩)⟩

private lemma principal_le_iSup_nat_cut {e : X} (he : 0 ≤ e) (x : X) :
    Band.principal e ≤ ⨆ n : ℕ, Band.principal (((n : ℝ) • e - x)⁺) := by
  set S : Band X := ⨆ n : ℕ, Band.principal (((n : ℝ) • e - x)⁺)
  rw [← compl_compl S, Band.le_compl_iff_inf_eq_bot]; by_contra hne
  have hex : ∃ y ∈ Band.principal e ⊓ Sᶜ, y ≠ 0 := by
    by_contra! hall; exact hne (eq_bot_iff.mpr fun y hy ↦ Band.mem_bot.mpr (hall y hy))
  obtain ⟨y, hyC, hy0⟩ := hex
  set C := Band.principal e ⊓ Sᶜ
  have hc_mem : |y| ∈ C := C.isBand.isOrderIdeal.abs_mem hyC
  have hc_pos : 0 < |y| := lt_of_le_of_ne (abs_nonneg y) fun h ↦ hy0 (abs_eq_zero_iff.mp h.symm)
  set b₀ := |y| ⊓ e
  have hb₀_mem : b₀ ∈ C :=
    C.isBand.isOrderIdeal.mem_of_nonneg_of_le (le_inf hc_pos.le he) inf_le_left hc_mem
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ hc_pos.ne' <| Band.mem_bot.mp <|
    (inf_compl_eq_bot : Band.principal e ⊓ (Band.principal e)ᶜ = ⊥) ▸ ⟨hc_mem.1,
      Band.principal_le_iff.mp (Band.principal_le_compl_principal_iff.mpr
        ((VectorLattice.disjoint_iff_of_nonneg hc_pos.le he).mpr h0))⟩
  refine hb₀_ne (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le
    (le_inf hc_pos.le he) (posPart_nonneg x) fun n ↦ ?_)
  set w := (n • b₀ - x⁺)⁺
  have hwC : w ∈ C := C.isBand.isOrderIdeal.mem_of_nonneg_of_le (posPart_nonneg _)
    (sup_le (sub_le_self _ (posPart_nonneg x)) (nsmul_nonneg (le_inf hc_pos.le he) n))
    (C.toSubmodule.nsmul_mem hb₀_mem n)
  have hw_le_cut : w ≤ ((n : ℝ) • e - x)⁺ := sup_le
    ((sub_le_sub (by rw [Nat.cast_smul_eq_nsmul]; exact nsmul_le_nsmul_right inf_le_right n)
      (le_posPart x)).trans (le_posPart _)) (posPart_nonneg _)
  have hwS : w ∈ S := le_iSup (fun m : ℕ ↦ Band.principal (((m : ℝ) • e - x)⁺)) n
    ((Band.principal _).isBand.isOrderIdeal.mem_of_nonneg_of_le (posPart_nonneg _) hw_le_cut
      (Band.mem_principal_self _))
  exact sub_nonpos.mp (posPart_eq_zero.mp
    (Band.mem_bot.mp ((inf_compl_eq_bot : S ⊓ Sᶜ = ⊥) ▸ ⟨hwS, hwC.2⟩)))

private lemma spectralVal_neg {e : X} (he : 0 ≤ e) (x : X) {U : MaedaOgasawaraSpace X}
    (hU : Band.principal e ∈ U) : spectralVal e (-x) U = -spectralVal e x U := by
  refine ereal_eq_of_forall_lt_coe_iff fun r ↦ ?_
  rw [spectralVal_lt_iff, ereal_neg_lt_iff, ← EReal.coe_neg, lt_spectralVal_iff he x hU]
  exact ⟨fun ⟨s, hsr, hsU⟩ ↦ ⟨-s,
      EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hsr]),
      by rwa [neg_smul, sub_neg_eq_add, add_comm, ← sub_neg_eq_add]⟩,
    fun ⟨t, htr, htU⟩ ↦ ⟨-t,
      EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp htr]),
      by rwa [neg_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]⟩⟩

private lemma spectralVal_zero {e : X} (he : 0 ≤ e) {U : MaedaOgasawaraSpace X}
    (hU : Band.principal e ∈ U) : spectralVal e 0 U = 0 := by
  refine ereal_eq_of_forall_lt_coe_iff fun r ↦ ?_
  rw [spectralVal_lt_iff, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  refine ⟨fun ⟨s, hsr, hsU⟩ ↦ ?_, fun hr ↦ ⟨r / 2, EReal.coe_lt_coe_iff.mpr (by linarith), ?_⟩⟩
  · by_contra! hr0
    have h0 : (s • e - 0)⁺ = 0 := by
      rw [sub_zero, posPart_eq_zero]
      exact smul_nonpos_of_nonpos_of_nonneg ((EReal.coe_lt_coe_iff.mp hsr).trans_le hr0).le he
    rw [h0, Band.principal_zero] at hsU
    exact U.bot_notMem hsU
  · have hr2 : 0 < r / 2 := half_pos hr
    rwa [sub_zero, posPart_eq_self.mpr (smul_nonneg hr2.le he),
      Band.principal_smul_of_ne_zero hr2.ne']

private lemma spectralVal_self {e : X} (he : 0 ≤ e) {U : MaedaOgasawaraSpace X}
    (hU : Band.principal e ∈ U) : spectralVal e e U = 1 := by
  refine ereal_eq_of_forall_lt_coe_iff fun r ↦ ?_
  rw [spectralVal_lt_iff, ← EReal.coe_one, EReal.coe_lt_coe_iff]
  refine ⟨fun ⟨s, hsr, hsU⟩ ↦ ?_,
    fun hr ↦ ⟨(1 + r) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), ?_⟩⟩
  · by_contra! hr1
    have hs1 : s - 1 ≤ 0 := by linarith [EReal.coe_lt_coe_iff.mp hsr]
    have h0 : (s • e - e)⁺ = 0 := by
      rw [show s • e - e = (s - 1) • e by rw [sub_smul, one_smul], posPart_eq_zero]
      exact smul_nonpos_of_nonpos_of_nonneg hs1 he
    rw [h0, Band.principal_zero] at hsU
    exact U.bot_notMem hsU
  · have hpos : 0 < (1 + r) / 2 - 1 := by linarith
    rwa [show ((1 + r) / 2) • e - e = ((1 + r) / 2 - 1) • e by rw [sub_smul, one_smul],
      posPart_eq_self.mpr (smul_nonneg hpos.le he), Band.principal_smul_of_ne_zero hpos.ne']

private lemma ereal_pos_mul_lt_coe_iff {c r : ℝ} (hc : 0 < c) (z : EReal) :
    (c : EReal) * z < (r : EReal) ↔ z < ((r / c : ℝ) : EReal) := by
  induction z with
  | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)]; simp [EReal.bot_lt_coe]
  | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]; simp
  | coe z₀ => rw [← EReal.coe_mul, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, lt_div_iff₀' hc]

private lemma spectralVal_smul_pos {e : X} {c : ℝ} (hc : 0 < c) (x : X)
    (U : MaedaOgasawaraSpace X) :
    spectralVal e (c • x) U = (c : EReal) * spectralVal e x U := by
  refine ereal_eq_of_forall_lt_coe_iff fun r ↦ ?_
  rw [spectralVal_lt_iff, ereal_pos_mul_lt_coe_iff hc, spectralVal_lt_iff]
  refine ⟨fun ⟨s, hsr, hsU⟩ ↦ ⟨s / c, EReal.coe_lt_coe_iff.mpr
      ((div_lt_div_iff_of_pos_right hc).mpr (EReal.coe_lt_coe_iff.mp hsr)), ?_⟩,
    fun ⟨t, htr, htU⟩ ↦ ⟨c * t, EReal.coe_lt_coe_iff.mpr
      ((lt_div_iff₀' hc).mp (EReal.coe_lt_coe_iff.mp htr)), ?_⟩⟩
  · have heq : s • e - c • x = c • ((s / c) • e - x) := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ s hc.ne']
    rwa [heq, VectorLattice.posPart_smul_of_nonneg hc.le,
      Band.principal_smul_of_ne_zero hc.ne'] at hsU
  · rw [show (c * t) • e - c • x = c • (t • e - x) by rw [smul_sub, mul_smul],
      VectorLattice.posPart_smul_of_nonneg hc.le, Band.principal_smul_of_ne_zero hc.ne']
    exact htU

private lemma spectralVal_smul {e : X} (he : 0 ≤ e) (c : ℝ) (x : X) {U : MaedaOgasawaraSpace X}
    (hU : Band.principal e ∈ U) :
    spectralVal e (c • x) U = (c : EReal) * spectralVal e x U := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [show c • x = -((-c) • x) by rw [neg_smul, neg_neg], spectralVal_neg he _ hU,
      spectralVal_smul_pos (neg_pos.mpr hc), EReal.coe_neg, neg_mul, neg_neg]
  · simp [spectralVal_zero he hU]
  · exact spectralVal_smul_pos hc x U

private lemma spectralVal_sup {e : X} (he : 0 ≤ e) (x y : X) (U : MaedaOgasawaraSpace X) :
    spectralVal e (x ⊔ y) U = spectralVal e x U ⊔ spectralVal e y U := by
  let _ : DistribLattice X := AddCommGroup.toDistribLattice X
  have hcut : ∀ s : ℝ, (s • e - (x ⊔ y))⁺ = (s • e - x)⁺ ⊓ (s • e - y)⁺ := fun s ↦ by
    rw [sub_sup, posPart_def, sup_inf_right, ← posPart_def, ← posPart_def]
  refine ereal_eq_of_forall_lt_coe_iff fun r ↦ ?_
  rw [sup_lt_iff, spectralVal_lt_iff, spectralVal_lt_iff, spectralVal_lt_iff]
  refine ⟨fun ⟨s, hsr, hsU⟩ ↦ ?_, fun ⟨⟨s₁, hs₁r, hs₁U⟩, ⟨s₂, hs₂r, hs₂U⟩⟩ ↦ ?_⟩
  · rw [hcut s, Band.principal_inf_of_nonneg (posPart_nonneg _) (posPart_nonneg _),
      StoneSpectrum.inf_mem_iff] at hsU
    exact ⟨⟨s, hsr, hsU.1⟩, ⟨s, hsr, hsU.2⟩⟩
  · refine ⟨max s₁ s₂, max_lt hs₁r hs₂r, ?_⟩
    rw [hcut, Band.principal_inf_of_nonneg (posPart_nonneg _) (posPart_nonneg _),
      StoneSpectrum.inf_mem_iff]
    exact ⟨U.mem_of_le (principal_posPart_sub_mono he x (le_max_left s₁ s₂)) hs₁U,
      U.mem_of_le (principal_posPart_sub_mono he y (le_max_right s₁ s₂)) hs₂U⟩

private lemma spectralVal_add_le_of_coe {e : X} (he : 0 ≤ e) {x y : X} {U : MaedaOgasawaraSpace X}
    (hU : Band.principal e ∈ U) {rx ry : ℝ}
    (hx : spectralVal e x U = (rx : EReal)) (hy : spectralVal e y U = (ry : EReal)) :
    spectralVal e (x + y) U ≤ ((rx + ry : ℝ) : EReal) := by
  by_contra! hlt
  obtain ⟨r, hrr, hrv⟩ := EReal.exists_between_coe_real hlt
  have hlt_r : rx + ry < r := EReal.coe_lt_coe_iff.mp hrr
  set s := rx + (r - (rx + ry)) / 2
  set t := ry + (r - (rx + ry)) / 2
  obtain ⟨r', hrr', hr'U⟩ := (lt_spectralVal_iff he (x + y) hU (r : EReal)).mp hrv
  have habs_r : |((x + y) - r' • e)⁺| ≤ |((x + y) - r • e)⁺| := by
    rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (posPart_nonneg _)]
    exact sup_le_sup_right (sub_le_sub_left
      (smul_le_smul_of_nonneg_right (EReal.coe_lt_coe_iff.mp hrr').le he) (x + y)) 0
  have hrU : Band.principal ((x + y) - r • e)⁺ ∈ U :=
    U.mem_of_le (Band.principal_mono_of_abs_le habs_r) hr'U
  have hle_sum : ((x + y) - r • e)⁺ ≤ (x - s • e)⁺ + (y - t • e)⁺ := by
    rw [show (x + y) - r • e = (x - s • e) + (y - t • e) by
      rw [show r = s + t by dsimp [s, t]; ring, add_smul]; abel]
    exact VectorLattice.posPart_add_le _ _
  set B := Band.principal (x - s • e)⁺ ⊔ Band.principal (y - t • e)⁺
  have hBU : B ∈ U := U.mem_of_le (Band.principal_le_iff.mpr
    (B.isBand.isOrderIdeal.mem_of_nonneg_of_le (posPart_nonneg _) hle_sum
      (B.toSubmodule.add_mem ((le_sup_left : Band.principal _ ≤ B) (Band.mem_principal_self _))
        ((le_sup_right : Band.principal _ ≤ B) (Band.mem_principal_self _))))) hrU
  rcases StoneSpectrum.sup_mem_iff.mp hBU with hsU | htU
  · have hle := le_spectralVal_of_mem he hsU; rw [hx, EReal.coe_le_coe_iff] at hle
    linarith [show rx < s by dsimp [s]; linarith]
  · have hle := le_spectralVal_of_mem he htU; rw [hy, EReal.coe_le_coe_iff] at hle
    linarith [show ry < t by dsimp [t]; linarith]

private lemma spectralVal_add_of_finite {e : X} (he : 0 ≤ e) {x y : X} {U : MaedaOgasawaraSpace X}
    (hU : Band.principal e ∈ U)
    (hx : spectralVal e x U ≠ ⊥ ∧ spectralVal e x U ≠ ⊤)
    (hy : spectralVal e y U ≠ ⊥ ∧ spectralVal e y U ≠ ⊤) :
    spectralVal e (x + y) U = spectralVal e x U + spectralVal e y U := by
  lift spectralVal e x U to ℝ using ⟨hx.2, hx.1⟩ with rx hrx
  lift spectralVal e y U to ℝ using ⟨hy.2, hy.1⟩ with ry hry
  rw [← EReal.coe_add]
  refine le_antisymm (spectralVal_add_le_of_coe he hU hrx.symm hry.symm) ?_
  have hnx : spectralVal e (-x) U = ((-rx : ℝ) : EReal) := by
    rw [spectralVal_neg he x hU, ← hrx, EReal.coe_neg]
  have hny : spectralVal e (-y) U = ((-ry : ℝ) : EReal) := by
    rw [spectralVal_neg he y hU, ← hry, EReal.coe_neg]
  have hneg := spectralVal_add_le_of_coe he hU hnx hny
  rwa [← neg_add_rev, add_comm y x, spectralVal_neg he (x + y) hU,
    show (-rx + -ry : ℝ) = -(rx + ry) by ring, EReal.coe_neg, EReal.neg_le_neg_iff] at hneg

private lemma spectralVal_nonpos_of_compl_mem {e : X} (he : 0 ≤ e) {x : X} (hx : 0 ≤ x)
    {U : MaedaOgasawaraSpace X} (hU : Band.principal e ∈ U)
    (hxU : (Band.principal x)ᶜ ∈ U) : spectralVal e x U ≤ 0 := by
  by_contra! hpos
  obtain ⟨r, hr0, hrv⟩ := (lt_spectralVal_iff he x hU 0).mp hpos
  have habs_x : |(x - r • e)⁺| ≤ |x| := by
    rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg hx]
    exact sup_le (sub_le_self x (smul_nonneg (EReal.coe_pos.mp hr0).le he)) hx
  have hx_mem : Band.principal x ∈ U := U.mem_of_le (Band.principal_mono_of_abs_le habs_x) hrv
  exact U.bot_notMem ((inf_compl_eq_bot : Band.principal x ⊓ (Band.principal x)ᶜ = ⊥) ▸
    StoneSpectrum.inf_mem_iff.mpr ⟨hx_mem, hxU⟩)

private lemma continuous_spectralVal_on_basicSet {e : X} (he : 0 ≤ e) (x : X) :
    Continuous (fun u : StoneSpectrum.basicSet (Band.principal e) ↦ spectralVal e x u.1) := by
  rw [OrderTopology.continuous_iff]; intro a; refine ⟨?_, ?_⟩
  · have hgt : (fun u : StoneSpectrum.basicSet (Band.principal e) ↦
          spectralVal e x u.1) ⁻¹' Ioi a =
        ⋃ (r : ℝ) (_ : a < (r : EReal)),
          Subtype.val ⁻¹' StoneSpectrum.basicSet (Band.principal (x - r • e)⁺) := by
      ext u; simp [lt_spectralVal_iff he x u.2 a]
    rw [hgt]; exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      (StoneSpectrum.isOpen_basicSet _).preimage continuous_subtype_val
  · have hlt : (fun u : StoneSpectrum.basicSet (Band.principal e) ↦
          spectralVal e x u.1) ⁻¹' Iio a =
        ⋃ (r : ℝ) (_ : (r : EReal) < a),
          Subtype.val ⁻¹' StoneSpectrum.basicSet (Band.principal (r • e - x)⁺) := by
      ext u; simp [spectralVal_lt_iff e x u.1 a]
    rw [hlt]; exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      (StoneSpectrum.isOpen_basicSet _).preimage continuous_subtype_val

/-! #### Weak-Unit Maeda–Ogasawara Representation (`maedaOgasawaraRepOfWeakUnit`) -/

private lemma mem_principal_of_isWeakUnit {e : X} (he : IsWeakUnit e)
    (U : MaedaOgasawaraSpace X) : Band.principal e ∈ U :=
  (isWeakUnit_iff_principal_eq_top.mp he).2 ▸ U.top_mem

private noncomputable def weakUnitContinuousMap {e : X} (he : IsWeakUnit e) (x : X) :
    C(MaedaOgasawaraSpace X, EReal) where
  toFun := spectralVal e x
  continuous_toFun := by
    rw [OrderTopology.continuous_iff]; intro a; refine ⟨?_, ?_⟩
    · rw [show spectralVal e x ⁻¹' Ioi a = ⋃ (r : ℝ) (_ : a < (r : EReal)),
        StoneSpectrum.basicSet (Band.principal (x - r • e)⁺) by
          ext U; simp [lt_spectralVal_iff he.1 x (mem_principal_of_isWeakUnit he U) a]]
      exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ StoneSpectrum.isOpen_basicSet _
    · rw [show spectralVal e x ⁻¹' Iio a = ⋃ (r : ℝ) (_ : (r : EReal) < a),
        StoneSpectrum.basicSet (Band.principal (r • e - x)⁺) by
          ext U; simp [spectralVal_lt_iff e x U a]]
      exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ StoneSpectrum.isOpen_basicSet _

private lemma dense_lt_top_weakUnit {e : X} (he : IsWeakUnit e) (x : X) :
    Dense {U : MaedaOgasawaraSpace X | spectralVal e x U < ⊤} := by
  have htop : (⨆ n : ℕ, Band.principal (((n : ℝ) • e - x)⁺)) = ⊤ :=
    top_unique ((isWeakUnit_iff_principal_eq_top.mp he).2 ▸ principal_le_iSup_nat_cut he.1 x)
  have hd : Dense (⋃ n : ℕ, StoneSpectrum.basicSet (Band.principal (((n : ℝ) • e - x)⁺))) := by
    rw [dense_iff_closure_eq, StoneSpectrum.closure_iUnion_basicSet, htop,
      StoneSpectrum.basicSet_top]
  have hsub : (⋃ n : ℕ, StoneSpectrum.basicSet (Band.principal (((n : ℝ) • e - x)⁺))) ⊆
      {U : MaedaOgasawaraSpace X | spectralVal e x U < ⊤} := by
    rintro U ⟨_, ⟨n, rfl⟩, hU⟩
    have hle : spectralVal e x U ≤ (n : EReal) := sInf_le ⟨(n : ℝ), hU, rfl⟩
    exact hle.trans_lt (EReal.coe_lt_top _)
  exact Dense.mono hsub hd

private noncomputable def weakUnitCInfty {e : X} (he : IsWeakUnit e) (x : X) :
    CInfty (MaedaOgasawaraSpace X) where
  toContinuousMap := weakUnitContinuousMap he x
  dense_finiteLocus := by
    have hsub₁ : {U : MaedaOgasawaraSpace X | spectralVal e (-x) U < ⊤} ⊆
        {U : MaedaOgasawaraSpace X | ⊥ < spectralVal e x U} := fun U h ↦ by
      change spectralVal e (-x) U < ⊤ at h
      rwa [spectralVal_neg he.1 x (mem_principal_of_isWeakUnit he U), ereal_neg_lt_top_iff] at h
    have hgt : Dense {U : MaedaOgasawaraSpace X | ⊥ < spectralVal e x U} :=
      Dense.mono hsub₁ (dense_lt_top_weakUnit he (-x))
    have hsub₂ : {U : MaedaOgasawaraSpace X | spectralVal e x U < ⊤} ∩
        {U : MaedaOgasawaraSpace X | ⊥ < spectralVal e x U} ⊆
        {U : MaedaOgasawaraSpace X | spectralVal e x U ≠ ⊥ ∧ spectralVal e x U ≠ ⊤} :=
      fun _ ⟨h1, h2⟩ ↦ ⟨h2.ne', h1.ne⟩
    exact Dense.mono hsub₂ ((dense_lt_top_weakUnit he x).inter_of_isOpen_left hgt
      (isOpen_Iio.preimage (weakUnitContinuousMap he x).continuous))

private noncomputable def weakUnitLinearMap {e : X} (he : IsWeakUnit e) :
    X →ₗ[ℝ] CInfty (MaedaOgasawaraSpace X) where
  toFun := weakUnitCInfty he
  map_add' x y :=
    cinfty_eq_of_eqOn_dense
      (Dense.inter_of_isOpen_left (weakUnitCInfty he x).dense_finiteLocus
        (weakUnitCInfty he y).dense_finiteLocus (CInfty.isOpen_finiteLocus _))
      fun U ⟨hx, hy⟩ ↦
        (spectralVal_add_of_finite he.1 (mem_principal_of_isWeakUnit he U) hx hy).trans
          (CInfty.add_apply_of_mem ⟨hx, hy⟩).symm
  map_smul' c x := CInfty.ext <| ContinuousMap.ext fun U ↦
    spectralVal_smul he.1 c x (mem_principal_of_isWeakUnit he U)

/-- Normalized Maeda–Ogasawara order-dense Riesz representation into
`CInfty (MaedaOgasawaraSpace X)` associated with a weak order unit `e : X`, mapping `e` to `1`
(`main.tex`, lines 541–542). -/
noncomputable def maedaOgasawaraRepOfWeakUnit {e : X} (he : IsWeakUnit e) :
    OrderDenseRieszRep (MaedaOgasawaraSpace X) X where
  toLinearMap := weakUnitLinearMap he
  isOrderDense := by
    set ι := weakUnitLinearMap he
    have hsup : ∀ x y : X, ι (x ⊔ y) = ι x ⊔ ι y := fun x y ↦ by
      ext U; exact spectralVal_sup he.1 x y U
    have hι_mono : Monotone ι := fun a b hab ↦ by rw [← sup_eq_right, ← hsup, sup_eq_right.mpr hab]
    have hinj : Function.Injective ι := by
      intro x₁ x₂ h
      set z := |x₁ - x₂|
      have habs : ι z = 0 := by
        change ι ((x₁ - x₂) ⊔ -(x₁ - x₂)) = 0
        rw [hsup, map_neg, map_sub, h, sub_self, neg_zero, sup_idem]
      have hz0 : z = 0 := IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le
          (abs_nonneg _) he.1 fun n ↦ by
        set r := ((n + 1 : ℕ) : ℝ)⁻¹
        have hr_pos : 0 < r := inv_pos.mpr (Nat.cast_pos.mpr n.succ_pos)
        have hemp : StoneSpectrum.basicSet (Band.principal (z - r • e)⁺) =
            StoneSpectrum.basicSet ⊥ := by
          rw [StoneSpectrum.basicSet_bot]; ext U; simp only [StoneSpectrum.mem_basicSet,
            mem_empty_iff_false, iff_false]; intro hm
          exact (EReal.coe_pos.mpr hr_pos).not_ge
            ((le_spectralVal_of_mem he.1 hm).trans_eq (DFunLike.congr_fun habs U))
        have hzr : z ≤ r • e := sub_nonpos.mp (posPart_eq_zero.mp
          (Band.principal_eq_bot_iff.mp (StoneSpectrum.basicSet_injective hemp)))
        have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
        have hn1 : ((n + 1 : ℕ) : ℝ) • z ≤ e :=
          calc ((n + 1 : ℕ) : ℝ) • z ≤ ((n + 1 : ℕ) : ℝ) • (r • e) :=
                smul_le_smul_of_nonneg_left hzr (Nat.cast_nonneg (n + 1))
            _ = (((n + 1 : ℕ) : ℝ) * r) • e := (mul_smul _ _ _).symm
            _ = e := by rw [mul_inv_cancel₀ hn0, one_smul]
        rw [Nat.cast_smul_eq_nsmul] at hn1
        exact (nsmul_le_nsmul_left (abs_nonneg _) (Nat.le_succ n)).trans hn1
      exact sub_eq_zero.mp (abs_eq_zero_iff.mp hz0)
    refine ⟨hinj, hsup, fun g hg ↦ ?_⟩
    have hex_U : ∃ U₀ : MaedaOgasawaraSpace X, 0 < g U₀ := by by_contra! h; exact hg.not_ge h
    obtain ⟨U₀, hU₀⟩ := hex_U
    obtain ⟨r, hr0, hrg⟩ := EReal.exists_between_coe_real hU₀
    have hr_pos : 0 < r := EReal.coe_pos.mp hr0
    obtain ⟨_, ⟨B, rfl⟩, hU₀B, hBO⟩ :=
      StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hrg
        (isOpen_Ioi.preimage g.toContinuousMap.continuous)
    have hBne : B ≠ ⊥ := fun h ↦ U₀.bot_notMem (h ▸ StoneSpectrum.mem_basicSet.mp hU₀B)
    have hex_y : ∃ y ∈ B, y ≠ 0 := by
      by_contra! hall; exact hBne (eq_bot_iff.mpr fun y hy ↦ Band.mem_bot.mpr (hall y hy))
    obtain ⟨y, hyB, hy0⟩ := hex_y
    have hy_pos : 0 < |y| :=
      lt_of_le_of_ne (abs_nonneg y) fun h ↦ hy0 (abs_eq_zero_iff.mp h.symm)
    set b₀ := |y| ⊓ e
    have hb₀_pos : 0 < b₀ := (isWeakUnit_iff_forall_pos_inf_pos.mp he).2 |y| hy_pos
    have hb₀B : b₀ ∈ B := B.isBand.isOrderIdeal.mem_of_nonneg_of_le hb₀_pos.le inf_le_left
      (B.isBand.isOrderIdeal.abs_mem hyB)
    set x := r • b₀
    have hx_pos : 0 < x := lt_of_le_of_ne (smul_nonneg hr_pos.le hb₀_pos.le) fun h0 ↦
      hb₀_pos.ne' (by rw [← inv_smul_smul₀ hr_pos.ne' b₀, show r • b₀ = 0 from h0.symm, smul_zero])
    have hιx_pos : 0 < ι x := lt_of_le_of_ne (by simpa using hι_mono hx_pos.le)
      fun h0 ↦ hx_pos.ne' (hinj (h0.symm.trans (map_zero ι).symm))
    refine ⟨x, hιx_pos, fun U ↦ ?_⟩
    by_cases hBU : U ∈ StoneSpectrum.basicSet B
    · have h1 : ι x U ≤ ι (r • e) U :=
        hι_mono (smul_le_smul_of_nonneg_left inf_le_right hr_pos.le) U
      have hre : ι (r • e) U = (r : EReal) := by
        change spectralVal e (r • e) U = (r : EReal)
        rw [spectralVal_smul he.1 r e (mem_principal_of_isWeakUnit he U),
          spectralVal_self he.1 (mem_principal_of_isWeakUnit he U), mul_one]
      exact (h1.trans_eq hre).trans (hBO hBU).le
    · have hxcU : (Band.principal x)ᶜ ∈ U := U.mem_of_le
        (Band.compl_anti (Band.principal_le_iff.mpr (B.toSubmodule.smul_mem r hb₀B)))
        ((U.mem_or_compl_mem B).resolve_left hBU)
      exact (spectralVal_nonpos_of_compl_mem he.1 hx_pos.le
        (mem_principal_of_isWeakUnit he U) hxcU).trans (hg.le U)

/-- Pointwise evaluation formula for `maedaOgasawaraRepOfWeakUnit`. -/
theorem maedaOgasawaraRepOfWeakUnit_apply {e : X} (he : IsWeakUnit e) (x : X)
    (U : MaedaOgasawaraSpace X) :
    maedaOgasawaraRepOfWeakUnit he x U =
      sInf {(r : EReal) | (r : ℝ) (_ : Band.principal (r • e - x)⁺ ∈ U)} := by rfl

/-- `maedaOgasawaraRepOfWeakUnit he` normalizes the weak unit `e` to `1` (`main.tex`,
lines 541–542). -/
@[simp, grind =]
theorem maedaOgasawaraRepOfWeakUnit_unit {e : X} (he : IsWeakUnit e) :
    maedaOgasawaraRepOfWeakUnit he e = 1 := by
  ext U; exact spectralVal_self he.1 (mem_principal_of_isWeakUnit he U)

/-! #### General Maeda–Ogasawara Representation (`maedaOgasawaraRep`) -/

omit [IsOrderedAddMonoid X] [Module ℝ X] [IsOrderedModule ℝ X] [IsArchimedeanLatticeGroup X] in
private lemma exists_max_disjoint_pos :
    ∃ E : Set X,
      Maximal (· ∈ {S : Set X | (∀ e ∈ S, 0 < e) ∧ S.Pairwise VectorLattice.Disjoint}) E := by
  refine zorn_subset _ fun c hc hchain ↦
    ⟨⋃₀ c, ⟨fun e ⟨S, hSc, heS⟩ ↦ (hc hSc).1 e heS, ?_⟩, fun _ hSc ↦ subset_sUnion_of_mem hSc⟩
  intro e₁ ⟨S₁, hS₁c, he₁⟩ e₂ ⟨S₂, hS₂c, he₂⟩ hne
  rcases hchain.total hS₁c hS₂c with h12 | h21
  · exact (hc hS₂c).2 (h12 he₁) he₂ hne
  · exact (hc hS₁c).2 he₁ (h21 he₂) hne

variable (X) in
private noncomputable def maxDisjointSet : Set X := exists_max_disjoint_pos.choose

omit [IsOrderedAddMonoid X] [Module ℝ X] [IsOrderedModule ℝ X] [IsArchimedeanLatticeGroup X] in
private lemma maxDisjointSet_pos {e : X} (he : e ∈ maxDisjointSet X) : 0 < e :=
  exists_max_disjoint_pos.choose_spec.prop.1 e he

omit [IsOrderedAddMonoid X] [Module ℝ X] [IsOrderedModule ℝ X] [IsArchimedeanLatticeGroup X] in
private lemma maxDisjointSet_pairwise : (maxDisjointSet X).Pairwise VectorLattice.Disjoint :=
  exists_max_disjoint_pos.choose_spec.prop.2

private lemma iSup_principal_maxDisjointSet :
    (⨆ e : maxDisjointSet X, Band.principal e.1) = ⊤ := by
  set S : Band X := ⨆ e : maxDisjointSet X, Band.principal e.1
  rw [← compl_eq_bot]; by_contra hne
  have hex : ∃ y ∈ Sᶜ, y ≠ 0 := by
    by_contra! hall; exact hne (eq_bot_iff.mpr fun y hy ↦ Band.mem_bot.mpr (hall y hy))
  obtain ⟨y, hyC, hy0⟩ := hex
  set c := |y|
  have hc_pos : 0 < c := lt_of_le_of_ne (abs_nonneg y) fun h ↦ hy0 (abs_eq_zero_iff.mp h.symm)
  have hcC : c ∈ Sᶜ := (Sᶜ).isBand.isOrderIdeal.abs_mem hyC
  have hdisj_all : ∀ e ∈ maxDisjointSet X, VectorLattice.Disjoint c e := fun e he ↦
    (Band.compl_anti (le_iSup (fun a : maxDisjointSet X ↦ Band.principal a.1) ⟨e, he⟩) hcC)
      e (Band.mem_principal_self e)
  have hins_prop : (∀ e ∈ insert c (maxDisjointSet X), 0 < e) ∧
      (insert c (maxDisjointSet X)).Pairwise VectorLattice.Disjoint :=
    ⟨by rintro e (rfl | he); exacts [hc_pos, maxDisjointSet_pos he],
     Set.pairwise_insert.mpr ⟨maxDisjointSet_pairwise,
       fun e he _ ↦ ⟨hdisj_all e he, (hdisj_all e he).symm⟩⟩⟩
  have heq : maxDisjointSet X = insert c (maxDisjointSet X) :=
    exists_max_disjoint_pos (X := X).choose_spec.eq_of_subset hins_prop (subset_insert c _)
  have hc_in : c ∈ maxDisjointSet X := by rw [heq]; exact mem_insert c _
  exact hc_pos.ne' (VectorLattice.disjoint_self_iff.mp (hdisj_all c hc_in))

variable (X) in
private def moDenseOpen : Set (MaedaOgasawaraSpace X) :=
  ⋃ e : maxDisjointSet X, StoneSpectrum.basicSet (Band.principal e.1)

private lemma isOpen_moDenseOpen : IsOpen (moDenseOpen X) :=
  isOpen_iUnion fun _ ↦ StoneSpectrum.isOpen_basicSet _

private lemma dense_moDenseOpen : Dense (moDenseOpen X) := by
  rw [dense_iff_closure_eq, moDenseOpen, StoneSpectrum.closure_iUnion_basicSet,
    iSup_principal_maxDisjointSet, StoneSpectrum.basicSet_top]

private noncomputable def moPiece (u : moDenseOpen X) : maxDisjointSet X :=
  (mem_iUnion.mp u.2).choose

private lemma mem_moPiece (u : moDenseOpen X) : Band.principal (moPiece u).1 ∈ u.1 :=
  (mem_iUnion.mp u.2).choose_spec

private lemma moPiece_eq_of_mem {u : moDenseOpen X} {e : maxDisjointSet X}
    (he : Band.principal e.1 ∈ u.1) : moPiece u = e := by
  by_contra hne
  have hinf : Band.principal (moPiece u).1 ⊓ Band.principal e.1 ∈ u.1 :=
    StoneSpectrum.inf_mem_iff.mpr ⟨mem_moPiece u, he⟩
  rw [Band.disjoint_iff_principal_inf_eq_bot.mp
    (maxDisjointSet_pairwise (moPiece u).2 e.2 (Subtype.coe_ne_coe.mpr hne))] at hinf
  exact u.1.bot_notMem hinf

private noncomputable def moLocalContinuousMap (x : X) : C(moDenseOpen X, EReal) where
  toFun u := spectralVal (moPiece u).1 x u.1
  continuous_toFun := continuous_def.mpr fun S hS ↦ isOpen_iff_forall_mem_open.mpr fun u hu ↦ by
    set e := moPiece u
    let V : Set (MaedaOgasawaraSpace X) := StoneSpectrum.basicSet (Band.principal e.1)
    let g : V → EReal := fun v ↦ spectralVal e.1 x v.1
    have hg_open : IsOpen (g ⁻¹' S) :=
      hS.preimage (continuous_spectralVal_on_basicSet (maxDisjointSet_pos e.2).le x)
    have hW_open : IsOpen ((Subtype.val : V → MaedaOgasawaraSpace X) '' (g ⁻¹' S)) :=
      (StoneSpectrum.isOpen_basicSet _).isOpenMap_subtype_val _ hg_open
    refine ⟨(Subtype.val : moDenseOpen X → MaedaOgasawaraSpace X) ⁻¹'
        ((Subtype.val : V → MaedaOgasawaraSpace X) '' (g ⁻¹' S)), ?_,
      hW_open.preimage continuous_subtype_val, ⟨⟨u.1, mem_moPiece u⟩, hu, rfl⟩⟩
    rintro w ⟨⟨v₀, hwV⟩, hwS, hw_eq⟩
    dsimp at hw_eq
    subst hw_eq
    change spectralVal (moPiece w).1 x w.1 ∈ S
    rw [moPiece_eq_of_mem hwV]
    exact hwS

private noncomputable def moGlobalContinuousMap (x : X) : C(MaedaOgasawaraSpace X, EReal) :=
  extendOfDense isOpen_moDenseOpen dense_moDenseOpen (moLocalContinuousMap x)

private lemma moGlobalContinuousMap_apply_of_mem (x : X) {U : MaedaOgasawaraSpace X}
    {e : maxDisjointSet X} (he : Band.principal e.1 ∈ U) :
    moGlobalContinuousMap x U = spectralVal e.1 x U := by
  have hUW : U ∈ moDenseOpen X := mem_iUnion.mpr ⟨e, he⟩
  have h := extendOfDense_coe isOpen_moDenseOpen dense_moDenseOpen
    (moLocalContinuousMap x) ⟨U, hUW⟩
  change moGlobalContinuousMap x U = spectralVal (moPiece ⟨U, hUW⟩).1 x U at h
  rwa [moPiece_eq_of_mem he] at h

private lemma dense_lt_top_moGlobal (x : X) :
    Dense {U : MaedaOgasawaraSpace X | moGlobalContinuousMap x U < ⊤} := by
  let f : maxDisjointSet X × ℕ → Band X :=
    fun p ↦ Band.principal p.1.1 ⊓ Band.principal (((p.2 : ℝ) • p.1.1 - x)⁺)
  have htop : (⨆ p, f p) = ⊤ := by
    have hle : ⊤ ≤ ⨆ p, f p := by
      rw [← iSup_principal_maxDisjointSet]
      refine iSup_le fun e ↦ ?_
      have h1 : Band.principal e.1 =
          Band.principal e.1 ⊓ ⨆ n : ℕ, Band.principal (((n : ℝ) • e.1 - x)⁺) :=
        (inf_eq_left.mpr (principal_le_iSup_nat_cut (maxDisjointSet_pos e.2).le x)).symm
      rw [h1, inf_iSup_eq]; exact iSup_le fun n ↦ le_iSup f (e, n)
    exact top_unique hle
  have hd : Dense (⋃ p, StoneSpectrum.basicSet (f p)) := by
    rw [dense_iff_closure_eq, StoneSpectrum.closure_iUnion_basicSet, htop,
      StoneSpectrum.basicSet_top]
  have hsub : (⋃ p, StoneSpectrum.basicSet (f p)) ⊆
      {U : MaedaOgasawaraSpace X | moGlobalContinuousMap x U < ⊤} := by
    rintro U ⟨_, ⟨⟨e, n⟩, rfl⟩, hU⟩
    dsimp [f] at hU
    obtain ⟨heU, hnU⟩ := StoneSpectrum.inf_mem_iff.mp hU
    change moGlobalContinuousMap x U < ⊤
    rw [moGlobalContinuousMap_apply_of_mem x heU]
    have hle : spectralVal e.1 x U ≤ (n : EReal) := sInf_le ⟨(n : ℝ), hnU, rfl⟩
    exact hle.trans_lt (EReal.coe_lt_top _)
  exact Dense.mono hsub hd

private noncomputable def moGlobalCInfty (x : X) : CInfty (MaedaOgasawaraSpace X) where
  toContinuousMap := moGlobalContinuousMap x
  dense_finiteLocus := by
    have hneg_eq : moGlobalContinuousMap (-x) = -moGlobalContinuousMap x :=
      DFunLike.coe_injective <| Continuous.ext_on dense_moDenseOpen
        (moGlobalContinuousMap (-x)).continuous (-moGlobalContinuousMap x).continuous
        fun U hUW ↦ by
          have he := mem_moPiece ⟨U, hUW⟩
          change moGlobalContinuousMap (-x) U = -moGlobalContinuousMap x U
          rw [moGlobalContinuousMap_apply_of_mem (-x) he,
            moGlobalContinuousMap_apply_of_mem x he,
            spectralVal_neg (maxDisjointSet_pos (moPiece ⟨U, hUW⟩).2).le x he]
    have hsub₁ : {U : MaedaOgasawaraSpace X | moGlobalContinuousMap (-x) U < ⊤} ⊆
        {U : MaedaOgasawaraSpace X | ⊥ < moGlobalContinuousMap x U} :=
      fun U h ↦ ereal_neg_lt_top_iff.mp (by simpa [hneg_eq] using h)
    have hgt : Dense {U : MaedaOgasawaraSpace X | ⊥ < moGlobalContinuousMap x U} :=
      Dense.mono hsub₁ (dense_lt_top_moGlobal (-x))
    have hsub₂ : {U : MaedaOgasawaraSpace X | moGlobalContinuousMap x U < ⊤} ∩
        {U : MaedaOgasawaraSpace X | ⊥ < moGlobalContinuousMap x U} ⊆
        {U : MaedaOgasawaraSpace X |
          moGlobalContinuousMap x U ≠ ⊥ ∧ moGlobalContinuousMap x U ≠ ⊤} :=
      fun _ ⟨h1, h2⟩ ↦ ⟨h2.ne', h1.ne⟩
    exact Dense.mono hsub₂ ((dense_lt_top_moGlobal x).inter_of_isOpen_left hgt
      (isOpen_Iio.preimage (moGlobalContinuousMap x).continuous))

private noncomputable def moGlobalLinearMap : X →ₗ[ℝ] CInfty (MaedaOgasawaraSpace X) where
  toFun := moGlobalCInfty
  map_add' x y := by
    have hfin_dense :
        Dense ((moGlobalCInfty x).finiteLocus ∩ (moGlobalCInfty y).finiteLocus) :=
      Dense.inter_of_isOpen_left (moGlobalCInfty x).dense_finiteLocus
        (moGlobalCInfty y).dense_finiteLocus (CInfty.isOpen_finiteLocus _)
    refine cinfty_eq_of_eqOn_dense
      (dense_moDenseOpen.inter_of_isOpen_left hfin_dense isOpen_moDenseOpen)
      fun U ⟨hUW, hx, hy⟩ ↦ ?_
    have he := mem_moPiece ⟨U, hUW⟩
    change moGlobalContinuousMap (x + y) U = _
    rw [CInfty.add_apply_of_mem ⟨hx, hy⟩, moGlobalContinuousMap_apply_of_mem (x + y) he]
    have hx' : spectralVal (moPiece ⟨U, hUW⟩).1 x U ≠ ⊥ ∧
        spectralVal (moPiece ⟨U, hUW⟩).1 x U ≠ ⊤ := by
      simpa [CInfty.mem_finiteLocus_iff, moGlobalCInfty,
        moGlobalContinuousMap_apply_of_mem x he] using hx
    have hy' : spectralVal (moPiece ⟨U, hUW⟩).1 y U ≠ ⊥ ∧
        spectralVal (moPiece ⟨U, hUW⟩).1 y U ≠ ⊤ := by
      simpa [CInfty.mem_finiteLocus_iff, moGlobalCInfty,
        moGlobalContinuousMap_apply_of_mem y he] using hy
    exact (spectralVal_add_of_finite (maxDisjointSet_pos (moPiece ⟨U, hUW⟩).2).le he hx' hy').trans
      (by
        change _ = moGlobalContinuousMap x U + moGlobalContinuousMap y U
        rw [moGlobalContinuousMap_apply_of_mem x he, moGlobalContinuousMap_apply_of_mem y he])
  map_smul' c x := cinfty_eq_of_eqOn_dense dense_moDenseOpen fun U hUW ↦ by
    have he := mem_moPiece ⟨U, hUW⟩
    change moGlobalContinuousMap (c • x) U = (c : EReal) * moGlobalContinuousMap x U
    rw [moGlobalContinuousMap_apply_of_mem (c • x) he, moGlobalContinuousMap_apply_of_mem x he,
      spectralVal_smul (maxDisjointSet_pos (moPiece ⟨U, hUW⟩).2).le c x he]

variable (X) in
/-- **Maeda–Ogasawara Representation** (`main.tex`, lines 142–144, 522–524): canonical order-dense
Riesz representation of any Archimedean real vector lattice `X` into
`CInfty (MaedaOgasawaraSpace X)`. -/
noncomputable def maedaOgasawaraRep : OrderDenseRieszRep (MaedaOgasawaraSpace X) X where
  toLinearMap := moGlobalLinearMap
  isOrderDense := by
    set ψ := moGlobalLinearMap (X := X)
    have hsup : ∀ x y : X, ψ (x ⊔ y) = ψ x ⊔ ψ y := fun x y ↦
      cinfty_eq_of_eqOn_dense dense_moDenseOpen fun U hUW ↦ by
        have he := mem_moPiece ⟨U, hUW⟩
        change moGlobalContinuousMap (x ⊔ y) U =
          moGlobalContinuousMap x U ⊔ moGlobalContinuousMap y U
        rw [moGlobalContinuousMap_apply_of_mem (x ⊔ y) he,
          moGlobalContinuousMap_apply_of_mem x he, moGlobalContinuousMap_apply_of_mem y he,
          spectralVal_sup (maxDisjointSet_pos (moPiece ⟨U, hUW⟩).2).le x y U]
    have hψ_mono : Monotone ψ := fun a b hab ↦ by rw [← sup_eq_right, ← hsup, sup_eq_right.mpr hab]
    have hinj : Function.Injective ψ := by
      intro x₁ x₂ h; by_contra hne
      set z := |x₁ - x₂|
      have hz_ne : z ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (abs_eq_zero_iff.mp h0))
      have hψz : ψ z = 0 := by
        change ψ ((x₁ - x₂) ⊔ -(x₁ - x₂)) = 0
        rw [hsup, map_neg, map_sub, h, sub_self, neg_zero, sup_idem]
      have htop_z : Band.principal z ⊓ (⨆ e : maxDisjointSet X, Band.principal e.1) =
          Band.principal z := by rw [iSup_principal_maxDisjointSet, inf_top_eq]
      rw [inf_iSup_eq] at htop_z
      have hex_e : ∃ e : maxDisjointSet X, Band.principal z ⊓ Band.principal e.1 ≠ ⊥ := by
        by_contra! hall
        exact mt Band.principal_eq_bot_iff.mp hz_ne (htop_z.symm.trans (iSup_eq_bot.mpr hall))
      obtain ⟨e, he_ne⟩ := hex_e
      have he_pos : 0 < e.1 := maxDisjointSet_pos e.2
      set y := z ⊓ e.1
      have hy_ne : y ≠ 0 := fun hy0 ↦ he_ne (Band.disjoint_iff_principal_inf_eq_bot.mp
        ((VectorLattice.disjoint_iff_of_nonneg (abs_nonneg _) he_pos.le).mpr hy0))
      have hy_nn : 0 ≤ y := le_inf (abs_nonneg _) he_pos.le
      have hψy : ψ y = 0 :=
        le_antisymm ((hψ_mono inf_le_left).trans_eq hψz) (by simpa using hψ_mono hy_nn)
      refine hy_ne (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hy_nn he_pos.le fun n ↦ ?_)
      set r := ((n + 1 : ℕ) : ℝ)⁻¹
      have hr_pos : 0 < r := inv_pos.mpr (Nat.cast_pos.mpr n.succ_pos)
      have hy1 : |(y - r • e.1)⁺| ≤ |y| := by
        rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg hy_nn]
        exact sup_le (sub_le_self y (smul_nonneg hr_pos.le he_pos.le)) hy_nn
      have hy2 : |y| ≤ |e.1| := by
        rw [abs_of_nonneg hy_nn, abs_of_nonneg he_pos.le]; exact inf_le_right
      have hsub_e : Band.principal (y - r • e.1)⁺ ≤ Band.principal e.1 :=
        (Band.principal_mono_of_abs_le hy1).trans (Band.principal_mono_of_abs_le hy2)
      have hemp : StoneSpectrum.basicSet (Band.principal (y - r • e.1)⁺) =
          StoneSpectrum.basicSet ⊥ := by
        rw [StoneSpectrum.basicSet_bot]; ext U
        simp only [StoneSpectrum.mem_basicSet, mem_empty_iff_false, iff_false]; intro hm
        have hv0 : spectralVal e.1 y U = 0 :=
          (moGlobalContinuousMap_apply_of_mem y (U.mem_of_le hsub_e hm)).symm.trans
            (DFunLike.congr_fun hψy U)
        exact (EReal.coe_pos.mpr hr_pos).not_ge ((le_spectralVal_of_mem he_pos.le hm).trans_eq hv0)
      have hyr : y ≤ r • e.1 := sub_nonpos.mp (posPart_eq_zero.mp
        (Band.principal_eq_bot_iff.mp (StoneSpectrum.basicSet_injective hemp)))
      have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
      have hn1 : ((n + 1 : ℕ) : ℝ) • y ≤ e.1 :=
        calc ((n + 1 : ℕ) : ℝ) • y ≤ ((n + 1 : ℕ) : ℝ) • (r • e.1) :=
              smul_le_smul_of_nonneg_left hyr (Nat.cast_nonneg (n + 1))
          _ = (((n + 1 : ℕ) : ℝ) * r) • e.1 := (mul_smul _ _ _).symm
          _ = e.1 := by rw [mul_inv_cancel₀ hn0, one_smul]
      rw [Nat.cast_smul_eq_nsmul] at hn1
      exact (nsmul_le_nsmul_left hy_nn (Nat.le_succ n)).trans hn1
    refine ⟨hinj, hsup, fun g hg ↦ ?_⟩
    have hex_U₁ : ∃ U₁ : MaedaOgasawaraSpace X, 0 < g U₁ := by by_contra! h; exact hg.not_ge h
    obtain ⟨U₁, hU₁⟩ := hex_U₁
    obtain ⟨U₀, hU₀_pos, hU₀W⟩ := dense_moDenseOpen.inter_open_nonempty {U | 0 < g U}
      (isOpen_Ioi.preimage g.toContinuousMap.continuous) ⟨U₁, hU₁⟩
    set e := moPiece ⟨U₀, hU₀W⟩
    have he_pos : 0 < e.1 := maxDisjointSet_pos e.2
    obtain ⟨r, hr0, hrg⟩ := EReal.exists_between_coe_real hU₀_pos
    have hr_pos : 0 < r := EReal.coe_pos.mp hr0
    obtain ⟨_, ⟨B, rfl⟩, hU₀B, hBO⟩ :=
      StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open
        (⟨mem_moPiece ⟨U₀, hU₀W⟩, hrg⟩ : U₀ ∈ StoneSpectrum.basicSet (Band.principal e.1) ∩
          {U | (r : EReal) < g U})
        ((StoneSpectrum.isOpen_basicSet _).inter (isOpen_Ioi.preimage g.toContinuousMap.continuous))
    have hB_le_e : B ≤ Band.principal e.1 :=
      StoneSpectrum.basicSet_subset_iff.mp fun _ hU ↦ (hBO hU).1
    have hBne : B ≠ ⊥ := fun h ↦ U₀.bot_notMem (h ▸ StoneSpectrum.mem_basicSet.mp hU₀B)
    have hex_y : ∃ y ∈ B, y ≠ 0 := by
      by_contra! hall; exact hBne (eq_bot_iff.mpr fun y hy ↦ Band.mem_bot.mpr (hall y hy))
    obtain ⟨y, hyB, hy0⟩ := hex_y
    have hy_pos : 0 < |y| :=
      lt_of_le_of_ne (abs_nonneg y) fun h ↦ hy0 (abs_eq_zero_iff.mp h.symm)
    have hyB_abs : |y| ∈ B := B.isBand.isOrderIdeal.abs_mem hyB
    set b₀ := |y| ⊓ e.1
    have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ hy_pos.ne' <| Band.mem_bot.mp <|
      (inf_compl_eq_bot : Band.principal e.1 ⊓ (Band.principal e.1)ᶜ = ⊥) ▸
        ⟨hB_le_e hyB_abs, Band.principal_le_iff.mp (Band.principal_le_compl_principal_iff.mpr
          ((VectorLattice.disjoint_iff_of_nonneg hy_pos.le he_pos.le).mpr h0))⟩
    have hb₀_pos : 0 < b₀ := lt_of_le_of_ne (le_inf hy_pos.le he_pos.le) (Ne.symm hb₀_ne)
    have hb₀B : b₀ ∈ B := B.isBand.isOrderIdeal.mem_of_nonneg_of_le hb₀_pos.le inf_le_left hyB_abs
    set x := r • b₀
    have hx_pos : 0 < x := lt_of_le_of_ne (smul_nonneg hr_pos.le hb₀_pos.le) fun h0 ↦
      hb₀_pos.ne' (by rw [← inv_smul_smul₀ hr_pos.ne' b₀, show r • b₀ = 0 from h0.symm, smul_zero])
    have hψx_pos : 0 < ψ x := lt_of_le_of_ne (by simpa using hψ_mono hx_pos.le)
      fun h0 ↦ hx_pos.ne' (hinj (h0.symm.trans (map_zero ψ).symm))
    refine ⟨x, hψx_pos, cinfty_le_of_leOn_dense dense_moDenseOpen fun U hUW ↦ ?_⟩
    set e' := moPiece ⟨U, hUW⟩
    have he'U : Band.principal e'.1 ∈ U := mem_moPiece ⟨U, hUW⟩
    have hxB : Band.principal x ≤ B := Band.principal_le_iff.mpr (B.toSubmodule.smul_mem r hb₀B)
    rcases eq_or_ne e' e with heq | hne_e
    · rw [heq] at he'U
      by_cases hBU : U ∈ StoneSpectrum.basicSet B
      · have h1 : ψ x U ≤ ψ (r • e.1) U :=
          hψ_mono (smul_le_smul_of_nonneg_left inf_le_right hr_pos.le) U
        have hre : ψ (r • e.1) U = (r : EReal) := by
          change moGlobalContinuousMap (r • e.1) U = (r : EReal)
          rw [moGlobalContinuousMap_apply_of_mem (r • e.1) he'U,
            spectralVal_smul he_pos.le r e.1 he'U, spectralVal_self he_pos.le he'U, mul_one]
        exact (h1.trans_eq hre).trans (hBO hBU).2.le
      · have hxcU : (Band.principal x)ᶜ ∈ U :=
          U.mem_of_le (Band.compl_anti hxB) ((U.mem_or_compl_mem B).resolve_left hBU)
        change moGlobalContinuousMap x U ≤ g U
        rw [moGlobalContinuousMap_apply_of_mem x he'U]
        exact (spectralVal_nonpos_of_compl_mem he_pos.le hx_pos.le he'U hxcU).trans (hg.le U)
    · have hxcU : (Band.principal x)ᶜ ∈ U := U.mem_of_le
        ((Band.principal_le_compl_principal_iff.mpr
          (maxDisjointSet_pairwise e'.2 e.2 (Subtype.coe_ne_coe.mpr hne_e))).trans
          (Band.compl_anti (hxB.trans hB_le_e))) he'U
      change moGlobalContinuousMap x U ≤ g U
      rw [moGlobalContinuousMap_apply_of_mem x he'U]
      exact (spectralVal_nonpos_of_compl_mem (maxDisjointSet_pos e'.2).le hx_pos.le he'U hxcU).trans
        (hg.le U)

variable (X) in
/-- **Maeda–Ogasawara Representation Theorem** (`main.tex`, lines 142–144): every Archimedean real
vector lattice `X` admits an order-dense Riesz representation into $C^\infty(K)$ on an extremally
disconnected compact Hausdorff space `K`. -/
theorem exists_orderDenseRieszRep :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : ExtremallyDisconnected K), Nonempty (OrderDenseRieszRep K X) :=
  ⟨MaedaOgasawaraSpace X, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨maedaOgasawaraRep X⟩⟩

/-- Weak-unit refinement of the Maeda–Ogasawara theorem (`main.tex`, lines 541–542): if `e` is a
weak order unit in an Archimedean real vector lattice `X`, there exists an order-dense Riesz
representation `ρ : OrderDenseRieszRep K X` on an extremally disconnected compact Hausdorff space
`K` satisfying `ρ e = 1`. -/
theorem exists_orderDenseRieszRep_of_isWeakUnit {e : X} (he : IsWeakUnit e) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : ExtremallyDisconnected K) (ρ : OrderDenseRieszRep K X), ρ e = 1 :=
  ⟨MaedaOgasawaraSpace X, inferInstance, inferInstance, inferInstance, inferInstance,
    maedaOgasawaraRepOfWeakUnit he, maedaOgasawaraRepOfWeakUnit_unit he⟩
end MaedaOgasawara

/-! ### 5. Unconditional Existence of Sup-Completion & Azouzi's Weak-Unit Supremum Proposition -/

section SupCompletionExistence
variable {X : Type u} [AddCommGroup X] [ConditionallyCompleteLattice X] [IsOrderedAddMonoid X]
  [Module ℝ X] [IsOrderedModule ℝ X]

variable (X) in
/-- Canonical functional sup-completion of any Dedekind complete real vector lattice `X`, obtained
by applying `FuncSupCompletion` to its Maeda–Ogasawara representation `maedaOgasawaraRep X`
(`main.tex`, lines 202–204). -/
@[expose]
noncomputable def canonicalSupCompletion : Type u :=
  let _ : IsArchimedeanLatticeGroup X :=
    isArchimedeanLatticeGroup_of_conditionallyCompleteLattice X
  FuncSupCompletion (maedaOgasawaraRep X)

namespace canonicalSupCompletion

/-- Additive commutative monoid structure on `canonicalSupCompletion X`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (canonicalSupCompletion X) :=
  let _ := isArchimedeanLatticeGroup_of_conditionallyCompleteLattice X
  inferInstanceAs (AddCommMonoid (FuncSupCompletion (maedaOgasawaraRep X)))

/-- `Module ℝ≥0` cone structure on `canonicalSupCompletion X`. -/
noncomputable instance instModuleNNReal : Module ℝ≥0 (canonicalSupCompletion X) :=
  let _ := isArchimedeanLatticeGroup_of_conditionallyCompleteLattice X
  inferInstanceAs (Module ℝ≥0 (FuncSupCompletion (maedaOgasawaraRep X)))

/-- Lattice structure on `canonicalSupCompletion X`. -/
noncomputable instance instLattice : Lattice (canonicalSupCompletion X) :=
  let _ := isArchimedeanLatticeGroup_of_conditionallyCompleteLattice X
  inferInstanceAs (Lattice (FuncSupCompletion (maedaOgasawaraRep X)))

/-- Greatest element `⊤` on `canonicalSupCompletion X`. -/
noncomputable instance instOrderTop : OrderTop (canonicalSupCompletion X) :=
  let _ := isArchimedeanLatticeGroup_of_conditionallyCompleteLattice X
  inferInstanceAs (OrderTop (FuncSupCompletion (maedaOgasawaraRep X)))

/-- Translation monotonicity on `canonicalSupCompletion X`. -/
noncomputable instance instIsOrderedAddMonoid : IsOrderedAddMonoid (canonicalSupCompletion X) :=
  let _ := isArchimedeanLatticeGroup_of_conditionallyCompleteLattice X
  inferInstanceAs (IsOrderedAddMonoid (FuncSupCompletion (maedaOgasawaraRep X)))

/-- Nonnegative scalar monotonicity on `canonicalSupCompletion X`. -/
noncomputable instance instPosSMulMonoNNReal : PosSMulMono ℝ≥0 (canonicalSupCompletion X) :=
  let _ := isArchimedeanLatticeGroup_of_conditionallyCompleteLattice X
  inferInstanceAs (PosSMulMono ℝ≥0 (FuncSupCompletion (maedaOgasawaraRep X)))

/-- Donner's sup-completion axioms (`IsSupCompletion`) on `canonicalSupCompletion X`. -/
noncomputable instance instIsSupCompletion : IsSupCompletion (canonicalSupCompletion X) :=
  let _ := isArchimedeanLatticeGroup_of_conditionallyCompleteLattice X
  inferInstanceAs (IsSupCompletion (FuncSupCompletion (maedaOgasawaraRep X)))

end canonicalSupCompletion

variable (X) in
/-- Canonical Riesz isomorphism between a Dedekind complete real vector lattice `X` and the
invertible part `InvertiblePart (canonicalSupCompletion X)` of its canonical sup-completion. -/
noncomputable def canonicalSupCompletionEquiv :
    RieszEquiv X (InvertiblePart (canonicalSupCompletion X)) :=
  let _ := isArchimedeanLatticeGroup_of_conditionallyCompleteLattice X
  FuncSupCompletion.invertiblePartEquiv (maedaOgasawaraRep X)

variable (X) in
/-- Every Dedekind complete (`ConditionallyCompleteLattice`) real vector lattice admits a
sup-completion (`main.tex`, lines 202–204). -/
theorem exists_supCompletion :
    ∃ (C : Type u) (_ : AddCommMonoid C) (_ : Module ℝ≥0 C) (_ : Lattice C)
      (_ : OrderTop C) (_ : IsOrderedAddMonoid C) (_ : PosSMulMono ℝ≥0 C)
      (_ : IsSupCompletion C), Nonempty (RieszEquiv X (InvertiblePart C)) :=
  ⟨canonicalSupCompletion X, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ⟨canonicalSupCompletionEquiv X⟩⟩

/-! #### Azouzi's Proposition (`main.tex`, lines 544–554): $u = \sup_n (n e \wedge u)$ -/

omit [IsOrderedAddMonoid X] [IsOrderedModule ℝ X] in
private lemma isLUB_nsmul_of_unit_eq_one {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
    (ρ : OrderDenseRieszRep K X) {e : X} (hunit : ρ e = 1)
    {u : FuncSupCompletion ρ} (hu : 0 ≤ u) :
    IsLUB (range fun n : ℕ ↦ (n • FuncSupCompletion.ofX ρ e) ⊓ u) u := by
  refine ⟨by rintro _ ⟨n, rfl⟩; exact inf_le_right, fun v hv t ↦ ?_⟩
  have hn_le : ∀ n : ℕ, ((n : EReal) ⊓ u t) ≤ v t := fun n ↦ by
    have hsmul : n • FuncSupCompletion.ofX ρ e = FuncSupCompletion.ofX ρ (n • e) := by
      induction n with
      | zero => simp
      | succ k ih => rw [succ_nsmul, succ_nsmul, FuncSupCompletion.ofX_add, ih]
    have hne_val : (n • FuncSupCompletion.ofX ρ e) t = (n : EReal) := by
      rw [hsmul, FuncSupCompletion.ofX_apply, ← Nat.cast_smul_eq_nsmul ℝ n e, map_smul,
        hunit, CInfty.smul_apply, CInfty.one_apply, mul_one]
      rfl
    have hvt : ((n • FuncSupCompletion.ofX ρ e) ⊓ u) t ≤ v t := hv ⟨n, rfl⟩ t
    rwa [FuncSupCompletion.inf_apply, hne_val] at hvt
  change u t ≤ v t
  rcases eq_or_ne (u t) ⊤ with htop | hne_top
  · rw [htop]; by_contra! hlt
    obtain ⟨r, hvr, _⟩ := EReal.exists_between_coe_real hlt
    obtain ⟨n, hrn⟩ := exists_nat_ge r
    have hnv : (n : EReal) ≤ v t := by simpa [htop] using hn_le n
    exact hvr.not_ge (((EReal.coe_le_coe_iff.mpr hrn).trans_eq (by norm_cast)).trans hnv)
  · lift u t to ℝ using ⟨hne_top, ((EReal.bot_lt_coe 0).trans_le (hu t)).ne'⟩ with ru
    obtain ⟨n, hrun⟩ := exists_nat_ge ru
    have hle_n : (ru : EReal) ≤ (n : EReal) :=
      (EReal.coe_le_coe_iff.mpr hrun).trans_eq (by norm_cast)
    simpa [inf_eq_right.mpr hle_n] using hn_le n

/-- Azouzi's proposition (`main.tex`, lines 544–554, `[Azouzi:19]`): if `e` is a weak order unit in
a Dedekind complete vector lattice `X` and `0 ≤ u` in a sup-completion `C` of `X` (`eC : RieszEquiv
X (InvertiblePart C)`), then `u = \sup_n (n • e \wedge u)`. -/
theorem IsSupCompletion.isLUB_nsmul_weakUnit_inf {C : Type*}
    [AddCommMonoid C] [Module ℝ≥0 C] [Lattice C] [OrderTop C]
    [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C] [IsSupCompletion C]
    (eC : RieszEquiv X (InvertiblePart C)) {e : X} (he : IsWeakUnit e) {u : C} (hu : 0 ≤ u) :
    IsLUB (range fun n : ℕ ↦ (n • (eC e : C)) ⊓ u) u := by
  let _ : IsArchimedeanLatticeGroup X := isArchimedeanLatticeGroup_of_conditionallyCompleteLattice X
  set ρ := maedaOgasawaraRepOfWeakUnit he
  set J := supCompletionOrderIso eC (FuncSupCompletion.invertiblePartEquiv ρ)
  have hlub := isLUB_nsmul_of_unit_eq_one ρ (maedaOgasawaraRepOfWeakUnit_unit he)
    (show 0 ≤ J u by simpa [map_zero] using J.toOrderIso.monotone hu)
  have himg : (range fun n : ℕ ↦ (n • FuncSupCompletion.ofX ρ e) ⊓ J u) =
      J '' (range fun n : ℕ ↦ (n • (eC e : C)) ⊓ u) := by
    ext w; simp only [mem_range, mem_image, exists_exists_eq_and]
    exact exists_congr fun n ↦ by
      rw [J.map_inf, map_nsmul, supCompletionOrderIso_coe_apply,
        FuncSupCompletion.invertiblePartEquiv_apply_val]
  rw [himg] at hlub
  exact J.isLUB_image.mp hlub

/-- `IsSupCompletion.supC` form of Azouzi's weak-unit proposition (`main.tex`, lines 544–554). -/
theorem IsSupCompletion.supC_nsmul_weakUnit_inf {C : Type*}
    [AddCommMonoid C] [Module ℝ≥0 C] [Lattice C] [OrderTop C]
    [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C] [IsSupCompletion C]
    (eC : RieszEquiv X (InvertiblePart C)) {e : X} (he : IsWeakUnit e) {u : C} (hu : 0 ≤ u) :
    IsSupCompletion.supC (range fun n : ℕ ↦ (n • (eC e : C)) ⊓ u) = u :=
  IsSupCompletion.supC_eq_of_isLUB (range_nonempty _)
    (IsSupCompletion.isLUB_nsmul_weakUnit_inf eC he hu)

/-- Concrete `FuncSupCompletion ρ` form of Azouzi's weak-unit proposition (`main.tex`,
lines 544–554): for any `ρ : OrderDenseRieszRep K X`, weak unit `e : X`, and `0 ≤ u`, `u` is the
least upper bound of `(n • ofX ρ e) ⊓ u`. -/
theorem FuncSupCompletion.isLUB_nsmul_weakUnit_inf {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
    (ρ : OrderDenseRieszRep K X) {e : X} (he : IsWeakUnit e) {u : FuncSupCompletion ρ}
    (hu : 0 ≤ u) :
    IsLUB (range fun n : ℕ ↦ (n • FuncSupCompletion.ofX ρ e) ⊓ u) u :=
  IsSupCompletion.isLUB_nsmul_weakUnit_inf (FuncSupCompletion.invertiblePartEquiv ρ) he hu

/-- `IsSupCompletion.supC` form on `FuncSupCompletion ρ` of Azouzi's weak-unit proposition. -/
theorem FuncSupCompletion.supC_nsmul_weakUnit_inf {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
    (ρ : OrderDenseRieszRep K X) {e : X} (he : IsWeakUnit e) {u : FuncSupCompletion ρ}
    (hu : 0 ≤ u) :
    IsSupCompletion.supC (range fun n : ℕ ↦ (n • FuncSupCompletion.ofX ρ e) ⊓ u) = u :=
  IsSupCompletion.supC_nsmul_weakUnit_inf (FuncSupCompletion.invertiblePartEquiv ρ) he hu
end SupCompletionExistence

end Papers.arxiv_2306_06248
