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

public import Papers.arxiv_2301_04728.AdjointFunctor
public import Papers.arxiv_2301_04728.PatchFrame

/-!
# Closed and Open Nuclei, the Patch Counit, and `Patch(X)` is Stone

Formalizes Section 7 (opening and Subsection 7.1) of Tosun and Escardó, *Patch Locale of a
Spectral Locale in Univalent Type Theory* (`arXiv:2301.04728v1`), proving Scott continuity of
closed and compact-open nuclei, establishing that the closed-nucleus frame homomorphism
`ε* : L → PatchFrame L` is perfect with right adjoint `j ↦ j ⊥`, proving Boolean complementation
of closed and compact-open nuclei in `PatchFrame L`, establishing Johnstone's nucleus decomposition
on spectral frames, and proving that `PatchFrame L` is a Stone locale.

## Main declarations

- `scottContinuous_of_compact_factor`: compact-element factorization criterion for Scott
  continuity on compactly generated frames.
- `closedPatch`, `closedPatchHom`, `openPatch`: closed nuclei (for arbitrary opens) and open
  nuclei (for compact opens in coherent/spectral frames) as elements of `PatchFrame L`.
- `closedPatchHom_rightAdjoint_apply`, `iSup_apply_of_isSmallDirected`,
  `sSup_apply_of_directedOn`, `isPerfectHom_closedPatchHom`: the right adjoint of `closedPatchHom`
  is `j ↦ j ⊥`, directed joins in `PatchFrame L` are computed pointwise, and `closedPatchHom` is
  perfect.
- `isCompl_closedPatch_openPatch`, `isClopen_closedPatch`, `isClopen_openPatch`,
  `compl_closedPatch`, `compl_openPatch`: Boolean complementation of closed and compact-open
  nuclei in `PatchFrame L`.
- `eq_iSup_closedPatch_inf_openPatch`, `iSup_closedPatch_inf_openPatch_eq`: Johnstone's
  decomposition of every Scott continuous nucleus into basic clopen meets.
- `patchBasis`, `isClopen_patchBasis`, `isFiniteJoinClosed_patchBasis`, `isBasis_patchBasis`,
  `isZeroDimensionalFrame_patchFrame`, `isCompactFrame_patchFrame`, `isStoneFrame_patchFrame`:
  zero-dimensionality, compactness, and Stone property of `PatchFrame L`.

## Source correspondence

- `patch-mfps.tex` (`arXiv:2301.04728v1`), `sec:coreflection`:
  - `lem:characterisation`: `scottContinuous_of_compact_factor`.
  - Unlabelled closed/open nucleus Scott-continuity lemma: `scottContinuous_closedNucleus`,
    `closedPatch`, `scottContinuous_openNucleus`, `openPatch`.
  - `lem:eps-ra-bot`: `closedPatchHom_rightAdjoint_apply`.
  - `lem:directed-computed-pointwise`: `iSup_apply_of_isSmallDirected`, `sSup_apply_of_directedOn`.
  - `lem:eps-perfect`: `isPerfectHom_closedPatchHom`.
  - `prop:complementation`: `isCompl_closedPatch_openPatch`.
  - `lem:johnstones-lemma`: `eq_iSup_closedPatch_inf_openPatch`.
  - `lem:last-step`: `iSup_closedPatch_inf_openPatch_eq`.
  - `lem:patch-zero-dimensional`: `patchBasis`, `isClopen_patchBasis`,
    `isFiniteJoinClosed_patchBasis`, `isBasis_patchBasis`, `isZeroDimensionalFrame_patchFrame`.
  - `thm:patch-is-stone`: `isCompactFrame_patchFrame`, `isStoneFrame_patchFrame`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_04728

open Order

/-! ### Compact factorization criterion and closed/open nuclei -/

section ClosedAndOpenNuclei

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- Compact-element characterization of Scott continuity: if `M` is compactly generated and
`h : L → M` is monotone such that every compact `c ≤ h u` factors through `h d` for some compact
`d ≤ u`, then `h` is Scott continuous. -/
theorem scottContinuous_of_compact_factor [IsCompactlyGenerated M] {h : L → M}
    (hmono : Monotone h)
    (hfac : ∀ (u : L) (c : M), IsCompactElement c → c ≤ h u →
      ∃ d : L, IsCompactElement d ∧ d ≤ u ∧ c ≤ h d) :
    ScottContinuous h := by
  rw [scottContinuous_iff_map_sSup]
  intro D hD_ne hD_dir
  refine le_antisymm ?_ (sSup_le fun _ ⟨d, hd, hde⟩ ↦ hde ▸ hmono (le_sSup hd))
  rw [← sSup_compact_le_eq (h (sSup D))]
  refine sSup_le fun c ⟨hc, hcle⟩ ↦ ?_
  obtain ⟨d, hd, hdu, hcd⟩ := hfac (sSup D) c hc hcle
  obtain ⟨x, hxD, hdx⟩ := (isCompactElement_iff_le_of_directed_sSup_le d).mp hd D hD_ne hD_dir hdu
  exact hcd.trans ((hmono hdx).trans (le_sSup ⟨x, hxD, rfl⟩))

/-- Every closed nucleus `Nucleus.closedNucleus u` (`v ↦ u ⊔ v`) on a frame `L` is Scott
continuous. -/
theorem scottContinuous_closedNucleus (u : L) : ScottContinuous (Nucleus.closedNucleus u) := by
  rw [scottContinuous_iff_map_sSup]
  intro D hD_ne _
  refine le_antisymm ?_ (sSup_le fun _ ⟨d, hd, hde⟩ ↦
    hde ▸ (Nucleus.closedNucleus u).monotone (le_sSup hd))
  change u ⊔ sSup D ≤ sSup ((fun v ↦ u ⊔ v) '' D)
  obtain ⟨d₀, hd₀⟩ := hD_ne
  refine sup_le ?_ ?_
  · exact le_sup_left.trans (le_sSup ⟨d₀, hd₀, rfl⟩)
  · exact sSup_le fun d hd ↦ le_sup_right.trans (le_sSup ⟨d, hd, rfl⟩)

/-- The closed nucleus associated to an open `u : L`, as an element of `PatchFrame L`. -/
def closedPatch (u : L) : PatchFrame L :=
  ⟨Nucleus.closedNucleus u, scottContinuous_closedNucleus u⟩

@[simp, grind =] lemma closedPatch_apply (u v : L) : closedPatch u v = u ⊔ v := rfl

@[simp] lemma toNucleus_closedPatch (u : L) :
    (closedPatch u).toNucleus = Nucleus.closedNucleus u := rfl

/-- Fundamental adjunction property of `closedPatch`: `closedPatch u ≤ j ↔ u ≤ j ⊥`. -/
@[simp, grind =]
theorem closedPatch_le_iff {u : L} {j : PatchFrame L} : closedPatch u ≤ j ↔ u ≤ j ⊥ := by
  refine ⟨fun h ↦ by simpa using h ⊥, fun h v ↦ ?_⟩
  exact sup_le (h.trans (j.monotone bot_le)) (j.le_apply v)

@[grind =]
theorem closedPatch_le_closedPatch_iff {u v : L} : closedPatch u ≤ closedPatch v ↔ u ≤ v := by
  simp [closedPatch_le_iff]

/-- `closedPatch` is injective. -/
theorem closedPatch_injective : Function.Injective (closedPatch (L := L)) :=
  fun _ _ h ↦ le_antisymm (closedPatch_le_closedPatch_iff.mp h.le)
    (closedPatch_le_closedPatch_iff.mp h.ge)

@[simp] lemma closedPatch_bot : closedPatch (⊥ : L) = ⊥ := by
  ext v; simp

@[simp] lemma closedPatch_top : closedPatch (⊤ : L) = ⊤ := by
  ext v; simp

theorem closedPatch_inf (u v : L) : closedPatch (u ⊓ v) = closedPatch u ⊓ closedPatch v := by
  ext w; exact sup_inf_right u v w

theorem closedPatch_sSup (S : Set L) : closedPatch (sSup S) = sSup (closedPatch '' S) := by
  refine le_antisymm ?_ (sSup_le fun _ ⟨u, hu, hue⟩ ↦ hue ▸ closedPatch_le_closedPatch_iff.mpr
    (le_sSup hu))
  rw [closedPatch_le_iff]
  refine sSup_le fun u hu ↦ ?_
  have hle : closedPatch u ≤ sSup (closedPatch '' S) := le_sSup ⟨u, hu, rfl⟩
  exact closedPatch_le_iff.mp hle

/-- The closed-nucleus frame homomorphism `ε* : FrameHom L (PatchFrame L)` sending `u ↦ closedPatch
u`. -/
def closedPatchHom : FrameHom L (PatchFrame L) where
  toFun := closedPatch
  map_inf' := closedPatch_inf
  map_top' := closedPatch_top
  map_sSup' := closedPatch_sSup

@[simp, grind =] lemma closedPatchHom_apply (u : L) : closedPatchHom u = closedPatch u := rfl

/-- `closedPatchHom` is injective. -/
theorem closedPatchHom_injective : Function.Injective (closedPatchHom (L := L)) :=
  closedPatch_injective

/-- In a coherent frame (in particular, any spectral frame), the open nucleus `Nucleus.openNucleus
c` (`v ↦ c ⇨ v`) induced by a compact open `c` is Scott continuous. -/
theorem scottContinuous_openNucleus [IsCoherentFrame L] {c : L} (hc : IsCompactElement c) :
    ScottContinuous (Nucleus.openNucleus c) := by
  refine scottContinuous_of_compact_factor (Nucleus.openNucleus c).monotone fun v c₁ hc₁ hle ↦ ?_
  refine ⟨c ⊓ c₁, IsCoherentFrame.isCompactElement_inf hc hc₁, ?_, ?_⟩
  · exact (inf_comm c c₁).le.trans (le_himp_iff.mp hle)
  · change c₁ ≤ c ⇨ (c ⊓ c₁)
    rw [le_himp_iff, inf_comm]

/-- The open nucleus induced by a compact open `c` in a coherent frame, as an element of
`PatchFrame L`. -/
def openPatch [IsCoherentFrame L] (c : L) (hc : IsCompactElement c) : PatchFrame L :=
  ⟨Nucleus.openNucleus c, scottContinuous_openNucleus hc⟩

@[simp, grind =] lemma openPatch_apply [IsCoherentFrame L] (c : L) (hc : IsCompactElement c)
    (v : L) : openPatch c hc v = c ⇨ v := rfl

@[simp] lemma toNucleus_openPatch [IsCoherentFrame L] (c : L) (hc : IsCompactElement c) :
    (openPatch c hc).toNucleus = Nucleus.openNucleus c := rfl

@[simp] lemma openPatch_bot [IsCoherentFrame L] :
    openPatch (⊥ : L) (by simp) = ⊤ := by
  ext v; simp

@[simp] lemma openPatch_top [IsCoherentFrame L] :
    openPatch (⊤ : L) IsCoherentFrame.isCompactElement_top = ⊥ := by
  ext v; simp

theorem openPatch_sup [IsCoherentFrame L] {c d : L}
    (hc : IsCompactElement c) (hd : IsCompactElement d) :
    openPatch (c ⊔ d) (hc.sup hd) = openPatch c hc ⊓ openPatch d hd := by
  ext v; simp [sup_himp_distrib]

end ClosedAndOpenNuclei

/-! ### Right adjoint of `ε*`, pointwise directed joins, and perfectness of `ε*` -/

section PatchCounit

variable {L : Type*} [Order.Frame L]

/-- The right adjoint `ε_* : PatchFrame L → L` of `closedPatchHom` evaluates a nucleus at `⊥`:
`closedPatchHom.rightAdjoint j = j ⊥`. -/
@[grind =]
theorem closedPatchHom_rightAdjoint_apply (j : PatchFrame L) :
    closedPatchHom.rightAdjoint j = j ⊥ := by
  have hgc : GaloisConnection (closedPatchHom (L := L)) (fun k : PatchFrame L ↦ k ⊥) :=
    fun _ _ ↦ closedPatch_le_iff
  exact closedPatchHom.gc.u_unique hgc (fun _ ↦ rfl)

/-- The join of a directed family of Scott continuous nuclei in `PatchFrame L` is computed
pointwise. -/
theorem iSup_apply_of_isSmallDirected {ι : Type*} {K : ι → PatchFrame L}
    (hK : IsSmallDirected K) (u : L) :
    (⨆ i, K i) u = ⨆ i, K i u := by
  refine le_antisymm ?_ (iSup_le fun i ↦ le_iSup K i u)
  rw [PatchFrame.iSup_apply]
  refine iSup_le fun s ↦ ?_
  have hex : ∀ t : List ι, ∃ m : ι, iterComp (fun i ↦ (K i).toPrenucleus) t ≤ (K m).toPrenucleus :=
    by
      intro t
      induction t with
      | nil =>
        obtain ⟨m₀⟩ := hK.1
        exact ⟨m₀, fun v ↦ (K m₀).le_apply v⟩
      | cons i t ih =>
        obtain ⟨m', hm'⟩ := ih
        obtain ⟨m, him, hm'm⟩ := hK.2 i m'
        refine ⟨m, fun v ↦ ?_⟩
        calc iterComp (fun j ↦ (K j).toPrenucleus) t (K i v)
          _ ≤ K m' (K i v) := hm' (K i v)
          _ ≤ K m (K m v) := (hm'm (K i v)).trans ((K m).monotone (him v))
          _ = K m v := (K m).idempotent v
  obtain ⟨m, hm⟩ := hex s
  exact (hm u).trans (le_iSup (fun i ↦ K i u) m)

/-- The supremum of a nonempty directed set of Scott continuous nuclei in `PatchFrame L` is
computed pointwise. -/
theorem sSup_apply_of_directedOn {D : Set (PatchFrame L)}
    (hD_ne : D.Nonempty) (hD_dir : DirectedOn (· ≤ ·) D) (u : L) :
    (sSup D) u = sSup ((fun j : PatchFrame L ↦ j u) '' D) := by
  have hdir : IsSmallDirected (Subtype.val : D → PatchFrame L) :=
    isSmallDirected_subtype_of_directedOn hD_ne hD_dir
  have hsSup : sSup D = ⨆ j : D, j.1 := by rw [sSup_eq_iSup, iSup_subtype']
  rw [hsSup, iSup_apply_of_isSmallDirected hdir u, sSup_image, iSup_subtype']

/-- The closed-nucleus frame homomorphism `closedPatchHom : FrameHom L (PatchFrame L)` is
perfect. -/
theorem isPerfectHom_closedPatchHom : IsPerfectHom (closedPatchHom (L := L)) := by
  rw [isPerfectHom_iff, scottContinuous_iff_map_sSup]
  intro D hD_ne hD_dir
  rw [closedPatchHom_rightAdjoint_apply, sSup_apply_of_directedOn hD_ne hD_dir ⊥]
  congr 1
  ext x
  simp only [Set.mem_image, closedPatchHom_rightAdjoint_apply]

end PatchCounit

/-! ### Complementation, Johnstone's decomposition, and `Patch(X)` is Stone -/

section PatchIsStone

universe w u

variable {L : Type u} [Order.Frame L]

/-- For a compact open `c` in a coherent frame `L`, `openPatch c hc` is the Boolean complement of
`closedPatch c` in `PatchFrame L`. -/
theorem isCompl_closedPatch_openPatch [IsCoherentFrame L] {c : L} (hc : IsCompactElement c) :
    IsCompl (closedPatch c) (openPatch c hc) := by
  refine IsCompl.of_eq ?_ ?_
  · ext v
    refine le_antisymm ?_ (le_inf le_sup_right le_himp)
    change (c ⊔ v) ⊓ (c ⇨ v) ≤ v
    rw [inf_sup_right]
    exact sup_le inf_himp_le inf_le_left
  · ext v
    refine le_antisymm le_top ?_
    set j : PatchFrame L := closedPatch c ⊔ openPatch c hc
    have h1 : closedPatch c ≤ j := le_sup_left
    have h2 : openPatch c hc ≤ j := le_sup_right
    calc (⊤ : L) = c ⇨ (c ⊔ v) := (himp_eq_top_iff.mpr le_sup_left).symm
      _ = openPatch c hc (closedPatch c v) := rfl
      _ ≤ j (closedPatch c v) := h2 (closedPatch c v)
      _ ≤ j (j v) := j.monotone (h1 v)
      _ = j v := j.idempotent v

/-- For a compact open `c` in a coherent frame, `closedPatch c` is clopen in `PatchFrame L`. -/
theorem isClopen_closedPatch [IsCoherentFrame L] {c : L} (hc : IsCompactElement c) :
    IsClopen (closedPatch c) :=
  (isClopen_iff_exists_isCompl (closedPatch c)).mpr ⟨openPatch c hc,
    isCompl_closedPatch_openPatch hc⟩

/-- For a compact open `c` in a coherent frame, `openPatch c hc` is clopen in `PatchFrame L`. -/
theorem isClopen_openPatch [IsCoherentFrame L] {c : L} (hc : IsCompactElement c) :
    IsClopen (openPatch c hc) :=
  (isClopen_iff_exists_isCompl (openPatch c hc)).mpr ⟨closedPatch c,
    (isCompl_closedPatch_openPatch hc).symm⟩

/-- In `PatchFrame L`, the pseudocomplement of `closedPatch c` for compact `c` is
`openPatch c hc`. -/
@[simp]
theorem compl_closedPatch [IsCoherentFrame L] {c : L} (hc : IsCompactElement c) :
    (closedPatch c)ᶜ = openPatch c hc :=
  (isCompl_closedPatch_openPatch hc).compl_eq

/-- In `PatchFrame L`, the pseudocomplement of `openPatch c hc` for compact `c` is
`closedPatch c`. -/
@[simp]
theorem compl_openPatch [IsCoherentFrame L] {c : L} (hc : IsCompactElement c) :
    (openPatch c hc)ᶜ = closedPatch c :=
  (isCompl_closedPatch_openPatch hc).symm.compl_eq

/-- In a coherent frame, `openPatch` sends binary meets of compact opens to binary joins in
`PatchFrame L`. -/
theorem openPatch_inf [IsCoherentFrame L] {c d : L}
    (hc : IsCompactElement c) (hd : IsCompactElement d) :
    openPatch (c ⊓ d) (IsCoherentFrame.isCompactElement_inf hc hd) =
      openPatch c hc ⊔ openPatch d hd := by
  have h1 := isCompl_closedPatch_openPatch hc
  have h2 := isCompl_closedPatch_openPatch hd
  have h12 : IsCompl (closedPatch (c ⊓ d)) (openPatch c hc ⊔ openPatch d hd) := by
    rw [closedPatch_inf]
    exact h1.inf_sup h2
  rw [← compl_closedPatch (IsCoherentFrame.isCompactElement_inf hc hd)]
  exact h12.compl_eq

/-- Johnstone's lemma for Scott continuous nuclei on a spectral locale: for any finite-join-closed
`w`-small basis `B : ι → L` of compact elements, every `j : PatchFrame L` equals
`⨆ n : ι, closedPatch (j (B n)) ⊓ openPatch (B n) (hc n)`. -/
theorem eq_iSup_closedPatch_inf_openPatch [IsCoherentFrame L] {ι : Type w} {B : ι → L}
    (hB : IsBasis B) (hc : ∀ i : ι, IsCompactElement (B i)) (hjoin : IsFiniteJoinClosed B)
    (j : PatchFrame L) :
    j = ⨆ n : ι, closedPatch (j (B n)) ⊓ openPatch (B n) (hc n) := by
  refine le_antisymm ?_ ?_
  · rw [← basicNucleiLe_iff_le hB hjoin]
    intro n
    have hle : closedPatch (j (B n)) ⊓ openPatch (B n) (hc n) ≤
        ⨆ k : ι, closedPatch (j (B k)) ⊓ openPatch (B k) (hc k) :=
      le_iSup (fun k : ι ↦ closedPatch (j (B k)) ⊓ openPatch (B k) (hc k)) n
    have hval := hle (B n)
    change (j (B n) ⊔ B n) ⊓ (B n ⇨ B n) ≤ _ at hval
    rw [himp_self, inf_top_eq, sup_eq_left.mpr (j.le_apply (B n))] at hval
    exact hval
  · refine iSup_le fun n v ↦ ?_
    change (j (B n) ⊔ v) ⊓ (B n ⇨ v) ≤ j v
    rw [inf_sup_right]
    refine sup_le ?_ (inf_le_left.trans (j.le_apply v))
    calc j (B n) ⊓ (B n ⇨ v)
      _ ≤ j (B n) ⊓ j (B n ⇨ v) := inf_le_inf_left _ (j.le_apply _)
      _ = j (B n ⊓ (B n ⇨ v)) := (map_inf j _ _).symm
      _ ≤ j v := j.monotone inf_himp_le

/-- Expansion of Johnstone's join into basic clopen meets `closedPatch (B m) ⊓ openPatch (B n)`
ranging over `B m ≤ j (B n)`. -/
theorem iSup_closedPatch_inf_openPatch_eq [IsCoherentFrame L] {ι : Type w} {B : ι → L}
    (hB : IsBasis B) (hc : ∀ i : ι, IsCompactElement (B i)) (j : PatchFrame L) :
    (⨆ n : ι, closedPatch (j (B n)) ⊓ openPatch (B n) (hc n)) =
      ⨆ (m : ι) (n : ι) (_ : B m ≤ j (B n)), closedPatch (B m) ⊓ openPatch (B n) (hc n) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ ?_
    have hjn : j (B n) = ⨆ (m : ι) (_ : B m ≤ j (B n)), B m :=
      (isBasis_iff_eq_iSup_le B).mp hB (j (B n))
    have hcl : closedPatch (j (B n)) =
        ⨆ (m : ι) (_ : B m ≤ j (B n)), closedPatch (B m) := by
      conv_lhs => rw [hjn]
      change closedPatchHom (⨆ (m : ι) (_ : B m ≤ j (B n)), B m) = _
      simp [map_iSup]
    rw [hcl, iSup_inf_eq]
    refine iSup_le fun m ↦ ?_
    rw [iSup_inf_eq]
    refine iSup_le fun hmn ↦ ?_
    exact le_iSup_of_le m (le_iSup₂ (f := fun k (_ : B m ≤ j (B k)) ↦
      closedPatch (B m) ⊓ openPatch (B k) (hc k)) n hmn)
  · refine iSup_le fun m ↦ iSup₂_le fun n hmn ↦ ?_
    refine le_iSup_of_le n ?_
    exact inf_le_inf_right _ (closedPatch_le_closedPatch_iff.mpr hmn)

/-- The canonical finite-join-closed clopen basis of `PatchFrame L` induced by a basis `B : ι → L`
of compact opens: `patchBasis B hc l = ⨆_{(m, n) ∈ l} (closedPatch (B m) ⊓ openPatch (B n))`. -/
def patchBasis [IsCoherentFrame L] {ι : Type*} (B : ι → L) (hc : ∀ i, IsCompactElement (B i))
    (l : List (ι × ι)) : PatchFrame L :=
  l.foldr (fun p x ↦ (closedPatch (B p.1) ⊓ openPatch (B p.2) (hc p.2)) ⊔ x) ⊥

@[simp] lemma patchBasis_nil [IsCoherentFrame L] {ι : Type*} (B : ι → L)
    (hc : ∀ i, IsCompactElement (B i)) : patchBasis B hc [] = ⊥ := rfl

@[simp] lemma patchBasis_cons [IsCoherentFrame L] {ι : Type*} (B : ι → L)
    (hc : ∀ i, IsCompactElement (B i)) (p : ι × ι) (l : List (ι × ι)) :
    patchBasis B hc (p :: l) =
      (closedPatch (B p.1) ⊓ openPatch (B p.2) (hc p.2)) ⊔ patchBasis B hc l := rfl

lemma patchBasis_singleton [IsCoherentFrame L] {ι : Type*} (B : ι → L)
    (hc : ∀ i, IsCompactElement (B i)) (m n : ι) :
    patchBasis B hc [(m, n)] = closedPatch (B m) ⊓ openPatch (B n) (hc n) :=
  sup_bot_eq _

@[simp] lemma patchBasis_append [IsCoherentFrame L] {ι : Type*} (B : ι → L)
    (hc : ∀ i, IsCompactElement (B i)) (l₁ l₂ : List (ι × ι)) :
    patchBasis B hc (l₁ ++ l₂) = patchBasis B hc l₁ ⊔ patchBasis B hc l₂ := by
  induction l₁ with
  | nil => simp
  | cons p l₁ ih => simp [ih, sup_assoc]

/-- Every element of `patchBasis B hc` is clopen in `PatchFrame L`. -/
theorem isClopen_patchBasis [IsCoherentFrame L] {ι : Type*} (B : ι → L)
    (hc : ∀ i, IsCompactElement (B i)) (l : List (ι × ι)) :
    IsClopen (patchBasis B hc l) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    exact ((isClopen_closedPatch (hc p.1)).inf (isClopen_openPatch (hc p.2))).sup ih

/-- `patchBasis B hc` is closed under finite joins. -/
theorem isFiniteJoinClosed_patchBasis [IsCoherentFrame L] {ι : Type*} (B : ι → L)
    (hc : ∀ i, IsCompactElement (B i)) :
    IsFiniteJoinClosed (patchBasis B hc) :=
  ⟨⟨[], rfl⟩, fun l₁ l₂ ↦ ⟨l₁ ++ l₂, patchBasis_append B hc l₁ l₂⟩⟩

/-- For a finite-join-closed `w`-small basis `B : ι → L` of compact opens, `patchBasis B hc` is a
`w`-small basis of `PatchFrame L`. -/
theorem isBasis_patchBasis [IsCoherentFrame L] {ι : Type w} {B : ι → L}
    (hB : IsBasis B) (hc : ∀ i : ι, IsCompactElement (B i)) (hjoin : IsFiniteJoinClosed B) :
    IsBasis (patchBasis B hc) := by
  intro j
  refine ⟨{p : ι × ι // B p.1 ≤ j (B p.2)}, fun p ↦ [p.1], ?_⟩
  conv_lhs =>
    rw [eq_iSup_closedPatch_inf_openPatch hB hc hjoin j,
      iSup_closedPatch_inf_openPatch_eq hB hc j]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun m ↦ iSup₂_le fun n hmn ↦ ?_
    have h := le_iSup (fun p : {p : ι × ι // B p.1 ≤ j (B p.2)} ↦ patchBasis B hc [p.1])
      ⟨(m, n), hmn⟩
    simpa [patchBasis_singleton] using h
  · refine iSup_le fun ⟨⟨m, n⟩, hmn⟩ ↦ ?_
    rw [patchBasis_singleton]
    exact le_iSup_of_le m (le_iSup₂ (f := fun k (_ : B m ≤ j (B k)) ↦
      closedPatch (B m) ⊓ openPatch (B k) (hc k)) n hmn)

/-- The patch frame `PatchFrame L` of any spectral locale is zero-dimensional. -/
theorem isZeroDimensionalFrame_patchFrame (hL : IsSpectralFrame.{w} L) :
    IsZeroDimensionalFrame.{w} (PatchFrame L) := by
  have : IsCoherentFrame L := hL.isCoherentFrame
  obtain ⟨ι, B, hB, hc, hjoin, _⟩ := hL.exists_joinMeetClosed_basis
  exact ⟨List (ι × ι), patchBasis B hc, isBasis_patchBasis hB hc hjoin, isClopen_patchBasis B hc⟩

/-- The patch frame `PatchFrame L` of any compact locale is compact. -/
theorem isCompactFrame_patchFrame (hL : IsCompactFrame L) :
    IsCompactFrame (PatchFrame L) := by
  rw [isCompactFrame_iff, ← map_top (closedPatchHom (L := L))]
  exact isPerfectHom_closedPatchHom.isSpectralHom ⊤ hL

/-- The patch locale `Patch(X)` of any spectral locale `X` is a Stone locale. -/
theorem isStoneFrame_patchFrame (hL : IsSpectralFrame.{w} L) :
    IsStoneFrame.{w} (PatchFrame L) :=
  ⟨isCompactFrame_patchFrame hL.isCompactFrame, isZeroDimensionalFrame_patchFrame hL⟩

end PatchIsStone

end Papers.arxiv_2301_04728
