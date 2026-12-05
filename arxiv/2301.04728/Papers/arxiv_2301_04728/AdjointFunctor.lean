module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayberk Tosun, Martín Hötzel Escardó, "Patch
   Locale of a Spectral Locale in Univalent Type Theory", arXiv:2301.04728 (v1),
   https://arxiv.org/abs/2301.04728v1, DOI: https://doi.org/10.46298/entics.10808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Frame.Subframe
public import Mathlib.Order.ScottContinuity
public import Papers.arxiv_2301_04728.BasesAndSpectral

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Adjoint Functor Theorem, Heyting Implications, and Perfect Frame Homomorphisms

Formalizes Section 4 of Tosun and Escardó, *Patch Locale of a Spectral Locale in Univalent Type
Theory* (`arXiv:2301.04728v1`), connecting the predicative small-basis right adjoint and Heyting
implication constructions directly to Mathlib's `GaloisConnection`, `himp`, `ScottContinuous`, and
`PaperLib`'s `FrameHom.rightAdjoint`.

## Main declarations

- `IsSmallJoinPreserving`, `IsSmallScottContinuous`,
  `isSmallScottContinuous_iff_scottContinuous`: small-family join preservation and Scott continuity,
  and equivalence with Mathlib's `ScottContinuous` on frames with a small basis.
- `basisRightAdjoint`, `galoisConnection_basisRightAdjoint`, `adjointFunctorTheorem`,
  `basisRightAdjoint_eq_frameHom_rightAdjoint`: the small-basis Adjoint Functor Theorem for frames
  and identification with `FrameHom.rightAdjoint`.
- `basisHimp`, `galoisConnection_inf_basisHimp`, `basisHimp_eq_himp`: predicative Heyting
  implication constructed from a small basis and identification with `⇨`.
- `IsPerfectHom`, `isPerfectHom_iff_isSmallScottContinuous`, `IsPerfectHom.map_wayBelow`,
  `IsPerfectHom.isSpectralHom`, `isPerfectHom_iff_isSpectralHom`: perfect frame homomorphisms,
  preservation of the way-below relation, and equivalence with spectral maps between spectral
  locales.

## Source correspondence

- `patch-mfps.tex` (`arXiv:2301.04728v1`), `sec:aft`:
  - `thm:aft`: `basisRightAdjoint`, `galoisConnection_basisRightAdjoint`, `adjointFunctorTheorem`,
    `basisRightAdjoint_eq_frameHom_rightAdjoint`.
  - `defn:heyting-implication`: `basisHimp`, `galoisConnection_inf_basisHimp`, `basisHimp_eq_himp`.
  - `defn:perfect-map`: `IsPerfectHom`, `isPerfectHom_iff_isSmallScottContinuous`.
  - `prop:perfect-resp-way-below`: `IsPerfectHom.map_wayBelow`, `IsPerfectHom.map_smallWayBelow`.
  - `cor:perfect-maps-are-spectral`: `IsPerfectHom.isSpectralHom`.
  - `lem:perfect-iff-spectral`: `isPerfectHom_iff_isSpectralHom_of_isCompactlyGenerated`,
    `isPerfectHom_iff_isSpectralHom`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_04728

open Order

/-! ### Small join preservation and Scott continuity -/

section SmallContinuity

universe w u v

variable {M : Type u} {L : Type v} [Order.Frame M] [Order.Frame L]

/-- A map `f : M → L` preserves joins of all `w`-small families. -/
def IsSmallJoinPreserving (f : M → L) : Prop :=
  ∀ (ι : Type w) (u : ι → M), f (⨆ i, u i) = ⨆ i, f (u i)

/-- Unfolding characterization of `IsSmallJoinPreserving`. -/
theorem isSmallJoinPreserving_def (f : M → L) :
    IsSmallJoinPreserving.{w} f =
      (∀ (ι : Type w) (u : ι → M), f (⨆ i, u i) = ⨆ i, f (u i)) := rfl

@[simp, grind =]
theorem isSmallJoinPreserving_iff (f : M → L) :
    IsSmallJoinPreserving.{w} f ↔ ∀ (ι : Type w) (u : ι → M), f (⨆ i, u i) = ⨆ i, f (u i) :=
  Iff.rfl

/-- A map `f : M → L` preserves joins of all `w`-small directed families. -/
def IsSmallScottContinuous (f : M → L) : Prop :=
  ∀ (ι : Type w) (u : ι → M), IsSmallDirected u → f (⨆ i, u i) = ⨆ i, f (u i)

/-- Unfolding characterization of `IsSmallScottContinuous`. -/
theorem isSmallScottContinuous_def (f : M → L) :
    IsSmallScottContinuous.{w} f =
      (∀ (ι : Type w) (u : ι → M), IsSmallDirected u → f (⨆ i, u i) = ⨆ i, f (u i)) := rfl

@[simp, grind =]
theorem isSmallScottContinuous_iff (f : M → L) :
    IsSmallScottContinuous.{w} f ↔
      ∀ (ι : Type w) (u : ι → M), IsSmallDirected u → f (⨆ i, u i) = ⨆ i, f (u i) :=
  Iff.rfl

/-- Any `IsSmallScottContinuous` map between frames is monotone. -/
theorem IsSmallScottContinuous.monotone {f : M → L} (hf : IsSmallScottContinuous.{w} f) :
    Monotone f := by
  intro x y hxy
  let u : ULift.{w} Bool → M := fun b ↦ if b.down then y else x
  have hu : IsSmallDirected u := by
    refine ⟨⟨ULift.up false⟩, fun a b ↦ ⟨ULift.up true, ?_, ?_⟩⟩
    · cases a with | up ba => cases ba <;> simp [u, hxy]
    · cases b with | up bb => cases bb <;> simp [u, hxy]
  have hsup : ⨆ b, u b = y := by
    refine le_antisymm (iSup_le fun b ↦ ?_) (le_iSup u (ULift.up true))
    cases b with | up bb => cases bb <;> simp [u, hxy]
  have hfx : f x ≤ ⨆ b, f (u b) := le_iSup (fun b ↦ f (u b)) (ULift.up false)
  rw [← hf (ULift.{w} Bool) u hu, hsup] at hfx
  exact hfx

/-- A `ScottContinuous` map between frames preserves indexed joins of directed families. -/
theorem scottContinuous_map_iSup {f : M → L} (hf : ScottContinuous f) {ι : Type*}
    {u : ι → M} (hu : IsSmallDirected u) :
    f (⨆ i, u i) = ⨆ i, f (u i) := by
  obtain ⟨hne, hdir⟩ := hu.range_nonempty_directedOn
  have hlub : IsLUB (Set.range u) (⨆ i, u i) := isLUB_iSup
  have h := (hf hne hdir hlub).sSup_eq.symm
  rw [← Set.range_comp, sSup_range] at h
  exact h

/-- On a complete lattice (here a frame), `ScottContinuous f` is equivalent to preserving `sSup`
of all nonempty directed sets (and monotonicity). -/
theorem scottContinuous_iff_map_sSup {f : M → L} :
    ScottContinuous f ↔
      ∀ (D : Set M), D.Nonempty → DirectedOn (· ≤ ·) D → f (sSup D) = sSup (f '' D) := by
  refine ⟨fun hf D hne hdir ↦ (hf hne hdir (isLUB_sSup D)).sSup_eq.symm,
    fun hf D hne hdir a ha ↦ ?_⟩
  have ha' : a = sSup D := ha.sSup_eq.symm
  rw [ha', hf D hne hdir]
  exact isLUB_sSup (f '' D)

/-- In a frame with a `w`-small basis, `IsSmallScottContinuous.{w} f` coincides with Mathlib's
`ScottContinuous f`. -/
theorem isSmallScottContinuous_iff_scottContinuous (hM : HasSmallBasis.{w} M) {f : M → L} :
    IsSmallScottContinuous.{w} f ↔ ScottContinuous f := by
  classical
  refine ⟨fun hf ↦ ?_, fun hf _ _ hu ↦ scottContinuous_map_iSup hf hu⟩
  have hf_mono : Monotone f := hf.monotone
  rw [scottContinuous_iff_map_sSup]
  intro D hD_ne hD_dir
  obtain ⟨ι, B, hB⟩ := hM
  let J : Type w := {F : Finset ι // ∃ d ∈ D, ∀ i ∈ F, B i ≤ d}
  let g : J → M := fun F ↦ F.1.sup B
  have hg_dir : IsSmallDirected g := by
    obtain ⟨d₀, hd₀⟩ := hD_ne
    refine ⟨⟨⟨∅, d₀, hd₀, by simp⟩⟩, fun ⟨F₁, d₁, hd₁, hF₁⟩ ⟨F₂, d₂, hd₂, hF₂⟩ ↦ ?_⟩
    obtain ⟨d, hd, h₁d, h₂d⟩ := hD_dir d₁ hd₁ d₂ hd₂
    refine ⟨⟨F₁ ∪ F₂, d, hd, fun i hi ↦ ?_⟩, ?_, ?_⟩
    · rcases Finset.mem_union.mp hi with h1 | h2
      · exact (hF₁ i h1).trans h₁d
      · exact (hF₂ i h2).trans h₂d
    · exact Finset.sup_mono Finset.subset_union_left
    · exact Finset.sup_mono Finset.subset_union_right
  have hsup : sSup D = ⨆ j : J, g j := by
    refine le_antisymm (sSup_le fun d hd ↦ ?_) (iSup_le fun ⟨F, d, hd, hFd⟩ ↦ ?_)
    · rw [(isBasis_iff_eq_iSup_le B).mp hB d]
      refine iSup₂_le fun i hi ↦ ?_
      have hiJ : {i} ∈ {F : Finset ι | ∃ d' ∈ D, ∀ k ∈ F, B k ≤ d'} :=
        ⟨d, hd, fun k hk ↦ by rw [Finset.mem_singleton.mp hk]; exact hi⟩
      calc B i = g ⟨{i}, hiJ⟩ := by simp [g]
        _ ≤ ⨆ j : J, g j := le_iSup g ⟨{i}, hiJ⟩
    · exact (Finset.sup_le hFd).trans (le_sSup hd)
  refine le_antisymm ?_ (sSup_le fun _ ⟨d, hd, hfd⟩ ↦ hfd ▸ hf_mono (le_sSup hd))
  rw [hsup, hf J g hg_dir]
  refine iSup_le fun ⟨F, d, hd, hFd⟩ ↦ ?_
  exact (hf_mono (Finset.sup_le hFd)).trans (le_sSup ⟨d, hd, rfl⟩)

end SmallContinuity

/-! ### Adjoint Functor Theorem and Heyting implications -/

section AFT

universe w u v

variable {M : Type u} {L : Type v} [Order.Frame M] [Order.Frame L]

/-- The predicative small-basis right adjoint candidate `v ↦ ⨆ {B i | f (B i) ≤ v}` of a map
`f : M → L` relative to a family `B : ι → M`. -/
def basisRightAdjoint {ι : Type w} (B : ι → M) (f : M → L) (v : L) : M :=
  ⨆ (i : ι) (_ : f (B i) ≤ v), B i

/-- Unfolding characterization of `basisRightAdjoint`. -/
theorem basisRightAdjoint_def {ι : Type w} (B : ι → M) (f : M → L) :
    basisRightAdjoint B f = fun v ↦ ⨆ (i : ι) (_ : f (B i) ≤ v), B i := rfl

@[simp, grind =]
lemma basisRightAdjoint_apply {ι : Type w} (B : ι → M) (f : M → L) (v : L) :
    basisRightAdjoint B f v = ⨆ (i : ι) (_ : f (B i) ≤ v), B i := rfl

/-- If `B : ι → M` is a `w`-small basis and `f : M → L` is monotone and preserves `w`-small joins,
then `basisRightAdjoint B f` is the right adjoint of `f`. -/
theorem galoisConnection_basisRightAdjoint {ι : Type w} {B : ι → M} (hB : IsBasis B)
    {f : M → L} (hf_mono : Monotone f) (hf_sup : IsSmallJoinPreserving.{w} f) :
    GaloisConnection f (basisRightAdjoint B f) := by
  intro u v
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨J, g, rfl⟩ := hB u
    refine iSup_le fun j ↦ le_iSup₂ (f := fun i _ ↦ B i) (g j) ?_
    exact (hf_mono (le_iSup (fun k ↦ B (g k)) j)).trans hle
  · calc f u
      _ ≤ f (⨆ (i : ι) (_ : f (B i) ≤ v), B i) := hf_mono hle
      _ = f (⨆ p : {i : ι // f (B i) ≤ v}, B p.1) := by rw [iSup_subtype']
      _ = ⨆ p : {i : ι // f (B i) ≤ v}, f (B p.1) := hf_sup _ _
      _ ≤ v := iSup_le fun p ↦ p.2

/-- Adjoint Functor Theorem for frames with small bases: a monotone map `f : M → L` from a frame
`M` with a `w`-small basis has a right adjoint if and only if it preserves joins of all `w`-small
families. -/
theorem adjointFunctorTheorem (hM : HasSmallBasis.{w} M) {f : M → L} (hf_mono : Monotone f) :
    (∃ g : L → M, GaloisConnection f g) ↔ IsSmallJoinPreserving.{w} f := by
  refine ⟨fun ⟨g, hgc⟩ ι u ↦ hgc.l_iSup, fun hf_sup ↦ ?_⟩
  obtain ⟨ι, B, hB⟩ := hM
  exact ⟨basisRightAdjoint B f, galoisConnection_basisRightAdjoint hB hf_mono hf_sup⟩

/-- For a frame homomorphism `f : FrameHom M L` and any `w`-small basis `B : ι → M`, the
small-basis right adjoint `basisRightAdjoint B f` agrees pointwise with `FrameHom.rightAdjoint`. -/
theorem basisRightAdjoint_eq_frameHom_rightAdjoint {ι : Type w} {B : ι → M} (hB : IsBasis B)
    (f : FrameHom M L) (v : L) :
    basisRightAdjoint B f v = f.rightAdjoint v := by
  have hgc : GaloisConnection f (basisRightAdjoint B f) :=
    galoisConnection_basisRightAdjoint hB (OrderHomClass.mono f) (fun _ _ ↦ map_iSup f _)
  exact hgc.u_unique f.gc (fun _ ↦ rfl)

/-- The predicative Heyting implication constructed from a `w`-small basis `B : ι → L` via the
Adjoint Functor Theorem applied to `· ⊓ u`. -/
def basisHimp {ι : Type w} (B : ι → L) (u v : L) : L :=
  basisRightAdjoint B (fun x ↦ x ⊓ u) v

/-- Unfolding characterization of `basisHimp`. -/
theorem basisHimp_def {ι : Type w} (B : ι → L) (u v : L) :
    basisHimp B u v = ⨆ (i : ι) (_ : B i ⊓ u ≤ v), B i := rfl

/-- `basisHimp B u` is the right adjoint of `· ⊓ u` whenever `B : ι → L` is a `w`-small basis. -/
theorem galoisConnection_inf_basisHimp {ι : Type w} {B : ι → L} (hB : IsBasis B) (u : L) :
    GaloisConnection (fun x ↦ x ⊓ u) (basisHimp B u) :=
  galoisConnection_basisRightAdjoint hB (fun _ _ h ↦ inf_le_inf_right u h)
    (fun _ w ↦ iSup_inf_eq w u)

/-- In any frame with a `w`-small basis `B`, the predicative Heyting implication `basisHimp B u v`
coincides with Mathlib's canonical Heyting implication `u ⇨ v`. -/
theorem basisHimp_eq_himp {ι : Type w} {B : ι → L} (hB : IsBasis B) (u v : L) :
    basisHimp B u v = u ⇨ v := by
  have hgc_himp : GaloisConnection (fun x ↦ x ⊓ u) (fun y ↦ u ⇨ y) := fun x y ↦ by
    dsimp only
    rw [le_himp_iff, inf_comm]
  exact (galoisConnection_inf_basisHimp hB u).u_unique hgc_himp (fun _ ↦ rfl)

end AFT

/-! ### Perfect frame homomorphisms and equivalence with spectral maps -/

section PerfectMaps

universe w u v

variable {M : Type u} {L : Type v} [Order.Frame M] [Order.Frame L]

/-- A frame homomorphism `f : FrameHom M L` (representing a continuous map of locales) is perfect
if its right adjoint `f.rightAdjoint : L → M` is Scott continuous. -/
def IsPerfectHom (f : FrameHom M L) : Prop :=
  ScottContinuous f.rightAdjoint

/-- Unfolding characterization of `IsPerfectHom`. -/
theorem isPerfectHom_def (f : FrameHom M L) :
    IsPerfectHom f = ScottContinuous f.rightAdjoint := rfl

@[simp, grind =]
theorem isPerfectHom_iff (f : FrameHom M L) :
    IsPerfectHom f ↔ ScottContinuous f.rightAdjoint := Iff.rfl

/-- When the codomain frame `L` has a `w`-small basis, `IsPerfectHom f` is equivalent to
`IsSmallScottContinuous.{w} f.rightAdjoint`. -/
theorem isPerfectHom_iff_isSmallScottContinuous (hL : HasSmallBasis.{w} L) (f : FrameHom M L) :
    IsPerfectHom f ↔ IsSmallScottContinuous.{w} f.rightAdjoint :=
  (isSmallScottContinuous_iff_scottContinuous hL).symm

variable (L) in
/-- The identity frame homomorphism is perfect. -/
theorem isPerfectHom_id : IsPerfectHom (FrameHom.id L) := by
  rw [isPerfectHom_iff, FrameHom.rightAdjoint_id]
  exact ScottContinuous.id

/-- Composition of perfect frame homomorphisms is perfect. -/
theorem IsPerfectHom.comp {N : Type*} [Order.Frame N]
    {g : FrameHom M L} {f : FrameHom N M} (hg : IsPerfectHom g) (hf : IsPerfectHom f) :
    IsPerfectHom (g.comp f) := by
  rw [isPerfectHom_iff, FrameHom.rightAdjoint_comp]
  change ScottContinuous (⇑f.rightAdjoint ∘ ⇑g.rightAdjoint)
  exact ScottContinuous.comp hg hf

/-- A perfect frame homomorphism respects the way-below relation `Order.WayBelow`. -/
theorem IsPerfectHom.map_wayBelow {f : FrameHom M L} (hf : IsPerfectHom f) {u v : M}
    (huv : WayBelow u v) : WayBelow (f u) (f v) := by
  rw [wayBelow_iff_sSup] at huv ⊢
  intro D hD_ne hD_dir hfv
  have hv : v ≤ f.rightAdjoint (sSup D) := (f.gc v (sSup D)).mp hfv
  have hsup : f.rightAdjoint (sSup D) = sSup (f.rightAdjoint '' D) :=
    (scottContinuous_iff_map_sSup.mp hf) D hD_ne hD_dir
  have hdir_img : DirectedOn (· ≤ ·) (f.rightAdjoint '' D) :=
    hD_dir.mono_comp (OrderHomClass.mono f.rightAdjoint)
  obtain ⟨_, ⟨d, hd, rfl⟩, hud⟩ := huv (hD_ne.image _) hdir_img (hsup ▸ hv)
  exact ⟨d, hd, (f.gc u d).mpr hud⟩

/-- A perfect frame homomorphism respects the `w`-small way-below relation `SmallWayBelow`. -/
theorem IsPerfectHom.map_smallWayBelow {f : FrameHom M L} (hf : IsPerfectHom f) {u v : M}
    (huv : SmallWayBelow.{w} u v) : SmallWayBelow.{w} (f u) (f v) := by
  intro ι g hg hfv
  have hv : v ≤ f.rightAdjoint (⨆ i, g i) := (f.gc v _).mp hfv
  have hsup : f.rightAdjoint (⨆ i, g i) = ⨆ i, f.rightAdjoint (g i) :=
    scottContinuous_map_iSup hf hg
  have hdir : IsSmallDirected (fun i ↦ f.rightAdjoint (g i)) :=
    ⟨hg.1, fun i j ↦ let ⟨k, hik, hjk⟩ := hg.2 i j
      ⟨k, OrderHomClass.mono f.rightAdjoint hik, OrderHomClass.mono f.rightAdjoint hjk⟩⟩
  obtain ⟨i, hi⟩ := huv ι (fun i ↦ f.rightAdjoint (g i)) hdir (hsup ▸ hv)
  exact ⟨i, (f.gc u (g i)).mpr hi⟩

/-- Every perfect frame homomorphism is spectral (preserves compact elements). -/
theorem IsPerfectHom.isSpectralHom {f : FrameHom M L} (hf : IsPerfectHom f) :
    IsSpectralHom f := by
  intro c hc
  rw [← wayBelow_self_iff_isCompactElement] at hc ⊢
  exact hf.map_wayBelow hc

/-- For a compactly generated domain frame `M` and any frame `L`, a frame homomorphism
`f : FrameHom M L` is perfect if and only if it is spectral. -/
theorem isPerfectHom_iff_isSpectralHom_of_isCompactlyGenerated [IsCompactlyGenerated M]
    (f : FrameHom M L) : IsPerfectHom f ↔ IsSpectralHom f := by
  refine ⟨IsPerfectHom.isSpectralHom, fun hf ↦ ?_⟩
  rw [isPerfectHom_iff, scottContinuous_iff_map_sSup]
  intro D hD_ne hD_dir
  refine le_antisymm ?_ (sSup_le fun _ ⟨d, hd, hfd⟩ ↦
    hfd ▸ OrderHomClass.mono f.rightAdjoint (le_sSup hd))
  rw [← sSup_compact_le_eq (f.rightAdjoint (sSup D))]
  refine sSup_le fun c ⟨hc, hcle⟩ ↦ ?_
  have hfc : f c ≤ sSup D := (f.gc c (sSup D)).mpr hcle
  obtain ⟨d, hd, hfcd⟩ := (isCompactElement_iff_le_of_directed_sSup_le (f c)).mp
    (hf c hc) D hD_ne hD_dir hfc
  exact ((f.gc c d).mp hfcd).trans (le_sSup ⟨d, hd, rfl⟩)

/-- For spectral frames `M` and `L`, a frame homomorphism `f : FrameHom M L` is perfect if and
only if it is spectral. -/
theorem isPerfectHom_iff_isSpectralHom (hM : IsSpectralFrame.{w} M) (f : FrameHom M L) :
    IsPerfectHom f ↔ IsSpectralHom f := by
  have : IsCompactlyGenerated M := hM.isCompactlyGenerated
  exact isPerfectHom_iff_isSpectralHom_of_isCompactlyGenerated f

end PerfectMaps

end Papers.arxiv_2301_04728
