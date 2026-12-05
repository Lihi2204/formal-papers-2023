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

public import Mathlib.Order.ScottContinuity
public import Papers.arxiv_2301_04728.BasesAndSpectral

/-!
# The Patch Frame of Scott Continuous Nuclei

Formalizes Sections 5 and 6 of Tosun and Escardó, *Patch Locale of a Spectral Locale in Univalent
Type Theory* (`arXiv:2301.04728v1`), constructing the meet-semilattice and complete frame
`PatchFrame L` of Scott continuous nuclei on a frame `L` directly via iterated compositions of
prenuclei, proving frame distributivity, bridging `PatchFrame L` as a subframe of Mathlib's
`Nucleus L`, and establishing the equivalence of the basic and pointwise nuclei orderings.

## Main declarations

- `PatchFrame`: the type of Scott continuous nuclei on a frame `L`, with `FunLike`, `InfHomClass`,
  `PartialOrder`, `SemilatticeInf`, `OrderTop`, and `OrderBot` instances.
- `scottContinuous_top_nucleus`, `scottContinuous_inf_nucleus`: closure of Scott continuous nuclei
  under finite meets.
- `iterComp`, `iterComp_append`, `iterComp_le_of_forall_le`, `scottContinuous_iterComp`,
  `isSmallDirected_iterComp`, `iterComp_inf_le_left`, `iterComp_inf_le_right`, `iterComp_inf_eq`:
  iterated composition `K*` of a family of prenuclei and its directedness, upper-bound,
  Scott-continuity, and meet-distributivity properties.
- `iSupPatch`, `le_iSupPatch`, `iSupPatch_le`, `inf_iSupPatch`: explicit join of a family of Scott
  continuous nuclei and frame distributivity.
- `PatchFrame.instCompleteLattice`, `PatchFrame.instFrame`, `PatchFrame.iSup_apply`,
  `PatchFrame.toNucleusHom`: complete lattice and `Order.Frame` instances on `PatchFrame L`, and
  the injective frame homomorphism into `Nucleus L`.
- `BasicNucleiLe`, `basicNucleiLe_iff_le`: the basic nuclei ordering on a frame with a small
  finite-join-closed basis and its equivalence with the pointwise order on `PatchFrame L`.

## Source correspondence

- `patch-mfps.tex` (`arXiv:2301.04728v1`):
  - `sec:meet-semilattice` (`defn:nuclei-semilattice`, `prop:sc-nuclei-semilattice`):
    `nuclei_meet_semilattice_pointwise`, `PatchFrame`, `scottContinuous_top_nucleus`,
    `scottContinuous_inf_nucleus`, `PatchFrame.instSemilatticeInf`, `PatchFrame.instOrderTop`.
  - `sec:joins` (`prop:app-lemma`–`prop:basic-ordering-iff`):
    `iterComp`, `iterComp_append`, `iterComp_le_of_forall_le`, `scottContinuous_iterComp`,
    `isSmallDirected_iterComp`, `iterComp_inf_le_left`, `iterComp_inf_le_right`,
    `iterComp_inf_eq`, `iSupPatch`, `inf_iSupPatch`, `PatchFrame.instFrame`,
    `BasicNucleiLe`, `basicNucleiLe_iff_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_04728

open Order

/-! ### Meet-semilattice of Scott continuous nuclei -/

section MeetSemilattice

variable {L : Type*} [Order.Frame L]

/-- The nuclei on a frame `L` form a meet-semilattice with top element under the pointwise order,
with `(⊤ : Nucleus L) u = ⊤` and `(j ⊓ k) u = j u ⊓ k u` (`defn:nuclei-semilattice`). -/
theorem nuclei_meet_semilattice_pointwise (j k : Nucleus L) :
    (j ≤ k ↔ ∀ u : L, j u ≤ k u) ∧
      (∀ u : L, (⊤ : Nucleus L) u = ⊤) ∧
      (∀ u : L, (j ⊓ k) u = j u ⊓ k u) :=
  ⟨Iff.rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The top nucleus `fun _ ↦ ⊤` on a frame `L` is Scott continuous. -/
theorem scottContinuous_top_nucleus : ScottContinuous (⇑(⊤ : Nucleus L)) := by
  change ScottContinuous (Function.const L (⊤ : L))
  exact ScottContinuous.const (⊤ : L)

/-- The pointwise meet `j ⊓ k` of two Scott continuous nuclei on a frame `L` is Scott
continuous. -/
theorem scottContinuous_inf_nucleus {j k : Nucleus L}
    (hj : ScottContinuous j) (hk : ScottContinuous k) :
    ScottContinuous (⇑(j ⊓ k)) := by
  intro D hD_ne hD_dir a ha
  have ha_eq : a = sSup D := ha.sSup_eq.symm
  have hjD : j (sSup D) = sSup (j '' D) := (hj hD_ne hD_dir (isLUB_sSup D)).sSup_eq.symm
  have hkD : k (sSup D) = sSup (k '' D) := (hk hD_ne hD_dir (isLUB_sSup D)).sSup_eq.symm
  have heq : (j ⊓ k) a = sSup ((⇑(j ⊓ k)) '' D) := by
    rw [ha_eq]
    refine le_antisymm ?_ (sSup_le fun _ ⟨d, hd, hde⟩ ↦ hde ▸ (j ⊓ k).monotone (le_sSup hd))
    change j (sSup D) ⊓ k (sSup D) ≤ sSup ((⇑(j ⊓ k)) '' D)
    rw [hjD, hkD, sSup_inf_sSup]
    refine iSup₂_le fun ⟨_, _⟩ ⟨⟨d₁, hd₁, h₁⟩, ⟨d₂, hd₂, h₂⟩⟩ ↦ ?_
    obtain ⟨d, hd, h₁d, h₂d⟩ := hD_dir d₁ hd₁ d₂ hd₂
    dsimp only at h₁ h₂ ⊢
    rw [← h₁, ← h₂]
    calc j d₁ ⊓ k d₂
      _ ≤ j d ⊓ k d := inf_le_inf (j.monotone h₁d) (k.monotone h₂d)
      _ = (j ⊓ k) d := rfl
      _ ≤ sSup ((⇑(j ⊓ k)) '' D) := le_sSup ⟨d, hd, rfl⟩
  rw [heq]
  exact isLUB_sSup ((⇑(j ⊓ k)) '' D)

end MeetSemilattice

/-- A Scott continuous (perfect) nucleus on a frame `L`, forming an element of the patch frame
`PatchFrame L`. -/
structure PatchFrame (L : Type*) [Order.Frame L] where
  /-- The underlying nucleus on `L`. -/
  toNucleus : Nucleus L
  /-- Scott continuity of the underlying nucleus. -/
  scottContinuous' : ScottContinuous toNucleus

namespace PatchFrame

section MeetSemilatticeInstances

variable {L : Type*} [Order.Frame L]

instance instFunLike : FunLike (PatchFrame L) L L where
  coe j := j.toNucleus
  coe_injective j k h := by
    obtain ⟨jn, _⟩ := j
    obtain ⟨kn, _⟩ := k
    congr!
    exact DFunLike.coe_injective h

instance instInfHomClass : InfHomClass (PatchFrame L) L L where
  map_inf j := j.toNucleus.map_inf'

/-- The projection `PatchFrame.toNucleus` is injective. -/
theorem toNucleus_injective : Function.Injective (toNucleus : PatchFrame L → Nucleus L) :=
  fun _ _ h ↦ DFunLike.coe_injective (congrArg (fun n : Nucleus L ↦ (n : L → L)) h)

@[simp] lemma coe_toNucleus (j : PatchFrame L) : ⇑j.toNucleus = j := rfl

@[simp] lemma coe_mk (n : Nucleus L) (h : ScottContinuous n) : ⇑(mk n h) = n := rfl

@[ext] lemma ext {j k : PatchFrame L} (h : ∀ u, j u = k u) : j = k :=
  DFunLike.ext j k h

instance instPartialOrder : PartialOrder (PatchFrame L) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

@[simp, norm_cast] lemma coe_le_coe {j k : PatchFrame L} : ⇑j ≤ ⇑k ↔ j ≤ k := Iff.rfl

lemma le_iff {j k : PatchFrame L} : j ≤ k ↔ ∀ u, j u ≤ k u := Iff.rfl

@[simp] lemma toNucleus_le_toNucleus {j k : PatchFrame L} :
    j.toNucleus ≤ k.toNucleus ↔ j ≤ k := Iff.rfl

/-- Every Scott continuous nucleus is inflationary. -/
lemma le_apply (j : PatchFrame L) (u : L) : u ≤ j u := j.toNucleus.le_apply

/-- Every Scott continuous nucleus is idempotent. -/
@[simp] lemma idempotent (j : PatchFrame L) (u : L) : j (j u) = j u := j.toNucleus.idempotent u

/-- Every Scott continuous nucleus is monotone. -/
lemma monotone (j : PatchFrame L) : Monotone j := j.toNucleus.monotone

/-- Every Scott continuous nucleus preserves `⊤`. -/
@[simp] lemma map_top (j : PatchFrame L) : j ⊤ = ⊤ := eq_top_iff.mpr (j.le_apply ⊤)

/-- Every element of `PatchFrame L` is Scott continuous. -/
lemma scottContinuous (j : PatchFrame L) : ScottContinuous j := j.scottContinuous'

/-- View a Scott continuous nucleus as a `Prenucleus L`. -/
def toPrenucleus (j : PatchFrame L) : Prenucleus L :=
  Prenucleus.ofNucleus j.toNucleus

@[simp, grind =] lemma toPrenucleus_apply (j : PatchFrame L) (u : L) :
    j.toPrenucleus u = j u := rfl

instance instTop : Top (PatchFrame L) where
  top := ⟨⊤, scottContinuous_top_nucleus⟩

@[simp, grind =] lemma top_apply (u : L) : (⊤ : PatchFrame L) u = ⊤ := rfl

@[simp] lemma toNucleus_top : (⊤ : PatchFrame L).toNucleus = ⊤ := rfl

instance instOrderTop : OrderTop (PatchFrame L) where
  le_top _ _ := le_top

instance instBot : Bot (PatchFrame L) where
  bot := ⟨⊥, ScottContinuous.id⟩

@[simp, grind =] lemma bot_apply (u : L) : (⊥ : PatchFrame L) u = u := rfl

@[simp] lemma toNucleus_bot : (⊥ : PatchFrame L).toNucleus = ⊥ := rfl

instance instOrderBot : OrderBot (PatchFrame L) where
  bot_le j u := j.le_apply u

instance instMin : Min (PatchFrame L) where
  min j k :=
    ⟨j.toNucleus ⊓ k.toNucleus, scottContinuous_inf_nucleus j.scottContinuous k.scottContinuous⟩

@[simp, grind =] lemma inf_apply (j k : PatchFrame L) (u : L) : (j ⊓ k) u = j u ⊓ k u := rfl

@[simp] lemma toNucleus_inf (j k : PatchFrame L) :
    (j ⊓ k).toNucleus = j.toNucleus ⊓ k.toNucleus := rfl

instance instSemilatticeInf : SemilatticeInf (PatchFrame L) where
  inf := (· ⊓ ·)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ u := le_inf (h₁ u) (h₂ u)

end MeetSemilatticeInstances

end PatchFrame

/-! ### Iterated composition of prenuclei -/

section IteratedComposition

variable {L : Type*} [Order.Frame L]

/-- Iterated composition `K*` of a family `K : ι → Prenucleus L` indexed by `List ι`:
`iterComp K [] = id` and `iterComp K (i :: s) = (iterComp K s).comp (K i)`. -/
def iterComp {ι : Type*} (K : ι → Prenucleus L) : List ι → Prenucleus L
  | [] => Prenucleus.id L
  | i :: s => (iterComp K s).comp (K i)

@[simp, grind =] lemma iterComp_nil {ι : Type*} (K : ι → Prenucleus L) :
    iterComp K [] = Prenucleus.id L := rfl

@[simp, grind =] lemma iterComp_cons {ι : Type*} (K : ι → Prenucleus L) (i : ι) (s : List ι) :
    iterComp K (i :: s) = (iterComp K s).comp (K i) := rfl

@[grind =] lemma iterComp_singleton {ι : Type*} (K : ι → Prenucleus L) (i : ι) :
    iterComp K [i] = K i := by
  ext u; simp

/-- Iterated composition reverses list concatenation: `iterComp K (s ++ t) = iterComp K t ∘
iterComp K s`. -/
theorem iterComp_append {ι : Type*} (K : ι → Prenucleus L) (s t : List ι) :
    iterComp K (s ++ t) = (iterComp K t).comp (iterComp K s) := by
  induction s with
  | nil => ext u; simp
  | cons i s ih =>
    ext u
    simp only [List.cons_append, iterComp_cons, Prenucleus.comp_apply, ih]

/-- If a nucleus `j` is an upper bound of a family `K` of prenuclei, then `j` is an upper bound of
the iterated composition family `iterComp K`. -/
theorem iterComp_le_of_forall_le {ι : Type*} {K : ι → Prenucleus L} {j : Nucleus L}
    (hj : ∀ i : ι, K i ≤ Prenucleus.ofNucleus j) (s : List ι) :
    iterComp K s ≤ Prenucleus.ofNucleus j := by
  induction s with
  | nil => intro u; exact j.le_apply
  | cons i s ih =>
    intro u
    calc iterComp K s (K i u)
      _ ≤ iterComp K s (j u) := (iterComp K s).monotone (hj i u)
      _ ≤ j (j u) := ih (j u)
      _ = j u := j.idempotent u

/-- If every prenucleus in `K` is Scott continuous, then every iterated composition `iterComp K s`
is Scott continuous. -/
theorem scottContinuous_iterComp {ι : Type*} {K : ι → Prenucleus L}
    (hK : ∀ i : ι, ScottContinuous (K i)) (s : List ι) :
    ScottContinuous (iterComp K s) := by
  induction s with
  | nil => exact ScottContinuous.id
  | cons i s ih => exact (hK i).comp ih

/-- The iterated composition family `iterComp K : List ι → Prenucleus L` is always directed. -/
theorem isSmallDirected_iterComp {ι : Type*} (K : ι → Prenucleus L) :
    IsSmallDirected (iterComp K) := by
  refine ⟨⟨[]⟩, fun s t ↦ ⟨s ++ t, ?_, ?_⟩⟩
  · intro u
    rw [iterComp_append, Prenucleus.comp_apply]
    exact (iterComp K t).le_apply (iterComp K s u)
  · intro u
    rw [iterComp_append, Prenucleus.comp_apply]
    exact (iterComp K t).monotone ((iterComp K s).le_apply u)

/-- Pointwise meet of a nucleus `j` and a prenucleus `p` as a prenucleus. -/
def infNucleusPrenucleus (j : Nucleus L) (p : Prenucleus L) : Prenucleus L where
  toFun u := j u ⊓ p u
  map_inf' u v := by
    rw [j.map_inf, p.map_inf]
    ac_rfl
  le_apply' u := le_inf j.le_apply (p.le_apply u)

@[simp, grind =] lemma infNucleusPrenucleus_apply (j : Nucleus L) (p : Prenucleus L) (u : L) :
    infNucleusPrenucleus j p u = j u ⊓ p u := rfl

/-- Each term of `{j ⊓ k_i}*` lies below the corresponding term of `{k_i}*`. -/
theorem iterComp_inf_le_left {ι : Type*} (j : Nucleus L) (K : ι → Prenucleus L) (s : List ι) :
    iterComp (fun i ↦ infNucleusPrenucleus j (K i)) s ≤ iterComp K s := by
  induction s with
  | nil => exact le_rfl
  | cons i s ih =>
    intro u
    calc iterComp (fun i ↦ infNucleusPrenucleus j (K i)) s (j u ⊓ K i u)
      _ ≤ iterComp (fun i ↦ infNucleusPrenucleus j (K i)) s (K i u) :=
        (iterComp (fun i ↦ infNucleusPrenucleus j (K i)) s).monotone inf_le_right
      _ ≤ iterComp K s (K i u) := ih (K i u)

/-- Each term of `{j ⊓ k_i}*` lies below `j`. -/
theorem iterComp_inf_le_right {ι : Type*} (j : Nucleus L) (K : ι → Prenucleus L) (s : List ι) :
    iterComp (fun i ↦ infNucleusPrenucleus j (K i)) s ≤ Prenucleus.ofNucleus j :=
  iterComp_le_of_forall_le (fun _ _ ↦ inf_le_left) s

/-- Exact distributivity identity for iterated compositions:
`iterComp (fun i ↦ j ⊓ K i) s u = j u ⊓ iterComp K s u`. -/
theorem iterComp_inf_eq {ι : Type*} (j : Nucleus L) (K : ι → Prenucleus L) (s : List ι) (u : L) :
    iterComp (fun i ↦ infNucleusPrenucleus j (K i)) s u = j u ⊓ iterComp K s u := by
  refine le_antisymm (le_inf (iterComp_inf_le_right j K s u) (iterComp_inf_le_left j K s u)) ?_
  induction s generalizing u with
  | nil => exact inf_le_right
  | cons i s ih =>
    have hj : j u ≤ j (j u ⊓ K i u) := by
      rw [j.map_inf, j.idempotent]
      exact le_inf le_rfl (j.monotone ((K i).le_apply u))
    have hα : j u ⊓ iterComp K s (K i u) ≤ iterComp K s (j u ⊓ K i u) := by
      rw [(iterComp K s).map_inf]
      exact inf_le_inf ((iterComp K s).le_apply (j u)) le_rfl
    calc j u ⊓ iterComp K s (K i u)
      _ ≤ j (j u ⊓ K i u) ⊓ iterComp K s (j u ⊓ K i u) := le_inf (inf_le_left.trans hj) hα
      _ ≤ iterComp (fun i ↦ infNucleusPrenucleus j (K i)) s (j u ⊓ K i u) := ih (j u ⊓ K i u)

end IteratedComposition

/-! ### Joins and the frame structure on `PatchFrame L` -/

section PatchFrameStructure

variable {L : Type*} [Order.Frame L]

private lemma map_iSup_of_scottContinuous {f : L → L} (hf : ScottContinuous f)
    {ι : Type*} {u : ι → L} (hu : IsSmallDirected u) :
    f (⨆ i, u i) = ⨆ i, f (u i) := by
  obtain ⟨hne, hdir⟩ := hu.range_nonempty_directedOn
  have h := (hf hne hdir (isLUB_iSup (f := u))).sSup_eq.symm
  rw [← Set.range_comp, sSup_range] at h
  exact h

/-- The join of a family `K : ι → PatchFrame L` of Scott continuous nuclei, defined pointwise by
`u ↦ ⨆ s : List ι, iterComp (fun i ↦ (K i).toPrenucleus) s u`. -/
def iSupPatch {ι : Type*} (K : ι → PatchFrame L) : PatchFrame L :=
  let P : ι → Prenucleus L := fun i ↦ (K i).toPrenucleus
  have hP_sc : ∀ s : List ι, ScottContinuous (iterComp P s) :=
    scottContinuous_iterComp (fun i ↦ (K i).scottContinuous)
  have hP_dir : IsSmallDirected (iterComp P) := isSmallDirected_iterComp P
  let n : Nucleus L :=
    { toFun := fun u ↦ ⨆ s : List ι, iterComp P s u
      le_apply' := fun u ↦ le_iSup (fun s : List ι ↦ iterComp P s u) []
      map_inf' := fun u v ↦ by
        refine le_antisymm ?_ ?_
        · refine iSup_le fun s ↦ ?_
          rw [(iterComp P s).map_inf]
          exact inf_le_inf (le_iSup (fun t ↦ iterComp P t u) s)
            (le_iSup (fun t ↦ iterComp P t v) s)
        · rw [iSup_inf_eq]
          refine iSup_le fun s ↦ ?_
          rw [inf_iSup_eq]
          refine iSup_le fun t ↦ ?_
          obtain ⟨r, hsr, htr⟩ := hP_dir.2 s t
          calc iterComp P s u ⊓ iterComp P t v
            _ ≤ iterComp P r u ⊓ iterComp P r v := inf_le_inf (hsr u) (htr v)
            _ = iterComp P r (u ⊓ v) := ((iterComp P r).map_inf u v).symm
            _ ≤ ⨆ w : List ι, iterComp P w (u ⊓ v) :=
              le_iSup (fun w : List ι ↦ iterComp P w (u ⊓ v)) r
      idempotent' := fun u ↦ by
        refine iSup_le fun s ↦ ?_
        have hu_dir : IsSmallDirected (fun t : List ι ↦ iterComp P t u) :=
          ⟨hP_dir.1, fun t₁ t₂ ↦ let ⟨r, h₁, h₂⟩ := hP_dir.2 t₁ t₂; ⟨r, h₁ u, h₂ u⟩⟩
        rw [map_iSup_of_scottContinuous (hP_sc s) hu_dir]
        refine iSup_le fun t ↦ ?_
        calc iterComp P s (iterComp P t u)
          _ = iterComp P (t ++ s) u := by rw [iterComp_append]; rfl
          _ ≤ ⨆ w : List ι, iterComp P w u := le_iSup (fun w : List ι ↦ iterComp P w u) (t ++ s) }
  { toNucleus := n
    scottContinuous' := by
      intro D hD_ne hD_dir a ha
      have ha_eq : a = sSup D := ha.sSup_eq.symm
      have hsc_s : ∀ s : List ι, iterComp P s (sSup D) = sSup ((iterComp P s) '' D) :=
        fun s ↦ (hP_sc s hD_ne hD_dir (isLUB_sSup D)).sSup_eq.symm
      have heq : n a = sSup (n '' D) := by
        rw [ha_eq]
        refine le_antisymm ?_ (sSup_le fun _ ⟨d, hd, hde⟩ ↦ hde ▸ n.monotone (le_sSup hd))
        refine iSup_le fun s ↦ ?_
        rw [hsc_s s]
        refine sSup_le fun _ ⟨d, hd, hde⟩ ↦ hde ▸ ?_
        exact (le_iSup (fun t : List ι ↦ iterComp P t d) s).trans (le_sSup ⟨d, hd, rfl⟩)
      rw [heq]
      exact isLUB_sSup (n '' D) }

/-- Pointwise evaluation formula for `iSupPatch`. -/
theorem iSupPatch_apply {ι : Type*} (K : ι → PatchFrame L) (u : L) :
    iSupPatch K u = ⨆ s : List ι, iterComp (fun i ↦ (K i).toPrenucleus) s u := rfl

/-- `iSupPatch K` is an upper bound of the family `K`. -/
theorem le_iSupPatch {ι : Type*} (K : ι → PatchFrame L) (i : ι) : K i ≤ iSupPatch K := by
  intro u
  rw [iSupPatch_apply]
  calc K i u = iterComp (fun j ↦ (K j).toPrenucleus) [i] u := by rw [iterComp_singleton]; rfl
    _ ≤ ⨆ s : List ι, iterComp (fun j ↦ (K j).toPrenucleus) s u :=
      le_iSup (fun s : List ι ↦ iterComp (fun j ↦ (K j).toPrenucleus) s u) [i]

/-- `iSupPatch K` is the least upper bound of `K` even among arbitrary nuclei `Nucleus L`. -/
theorem iSupPatch_toNucleus_le {ι : Type*} {K : ι → PatchFrame L} {j : Nucleus L}
    (hj : ∀ i, (K i).toNucleus ≤ j) : (iSupPatch K).toNucleus ≤ j := by
  intro u
  exact iSup_le fun s ↦ iterComp_le_of_forall_le hj s u

/-- `iSupPatch K` is the least upper bound of `K` in `PatchFrame L`. -/
theorem iSupPatch_le {ι : Type*} {K : ι → PatchFrame L} {j : PatchFrame L}
    (hj : ∀ i, K i ≤ j) : iSupPatch K ≤ j :=
  iSupPatch_toNucleus_le hj

/-- Frame distributivity in `PatchFrame L`: `j ⊓ iSupPatch K = iSupPatch (fun i ↦ j ⊓ K i)`. -/
theorem inf_iSupPatch {ι : Type*} (j : PatchFrame L) (K : ι → PatchFrame L) :
    j ⊓ iSupPatch K = iSupPatch (fun i ↦ j ⊓ K i) := by
  ext u
  rw [PatchFrame.inf_apply, iSupPatch_apply, iSupPatch_apply, inf_iSup_eq]
  refine iSup_congr fun s ↦ ?_
  exact (iterComp_inf_eq j.toNucleus (fun i ↦ (K i).toPrenucleus) s u).symm

namespace PatchFrame

/-- `iSupPatch (Subtype.val : S → PatchFrame L)` is the least upper bound of `S`. -/
theorem isLUB_sSupPatch (S : Set (PatchFrame L)) :
    IsLUB S (iSupPatch (Subtype.val : S → PatchFrame L)) :=
  ⟨fun j hj ↦ le_iSupPatch (Subtype.val : S → PatchFrame L) ⟨j, hj⟩,
   fun _ hU ↦ iSupPatch_le fun ⟨_, hj⟩ ↦ hU hj⟩

instance instSupSet : SupSet (PatchFrame L) where
  sSup S := iSupPatch (Subtype.val : S → PatchFrame L)

instance instInfSet : InfSet (PatchFrame L) where
  sInf S := iSupPatch (Subtype.val : {j : PatchFrame L | ∀ k ∈ S, j ≤ k} → PatchFrame L)

instance instMax : Max (PatchFrame L) where
  max j k := iSupPatch (fun b : Bool ↦ cond b j k)

instance instCompleteLattice : CompleteLattice (PatchFrame L) where
  le := (· ≤ ·)
  le_refl := le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm
  inf := (· ⊓ ·)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ u := le_inf (h₁ u) (h₂ u)
  top := ⊤
  le_top _ _ := le_top
  bot := ⊥
  bot_le j u := j.le_apply u
  sup := (· ⊔ ·)
  le_sup_left j k := le_iSupPatch (fun b : Bool ↦ cond b j k) true
  le_sup_right j k := le_iSupPatch (fun b : Bool ↦ cond b j k) false
  sup_le _ _ _ h₁ h₂ := iSupPatch_le fun b ↦ by cases b <;> assumption
  sSup := sSup
  isLUB_sSup := isLUB_sSupPatch
  sInf := sInf
  isGLB_sInf S :=
    ⟨fun k hk ↦ (isLUB_sSupPatch _).2 fun _ hj ↦ hj k hk,
     fun _ hj ↦ (isLUB_sSupPatch _).1 hj⟩

/-- Indexed joins in `PatchFrame L` agree with `iSupPatch`. -/
theorem iSup_eq_iSupPatch {ι : Type*} (K : ι → PatchFrame L) :
    (⨆ i, K i) = iSupPatch K :=
  le_antisymm (iSup_le (le_iSupPatch K)) (iSupPatch_le (le_iSup K))

/-- Pointwise evaluation formula for arbitrary indexed joins in `PatchFrame L`. -/
theorem iSup_apply {ι : Type*} (K : ι → PatchFrame L) (u : L) :
    (⨆ i, K i) u = ⨆ s : List ι, iterComp (fun i ↦ (K i).toPrenucleus) s u := by
  rw [iSup_eq_iSupPatch, iSupPatch_apply]

/-- `PatchFrame L` is a frame (`Order.Frame`), with binary meets distributing over arbitrary
joins. -/
instance instFrame : Order.Frame (PatchFrame L) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun j S ↦ by
        change j ⊓ iSupPatch (Subtype.val : S → PatchFrame L) ≤ ⨆ k ∈ S, j ⊓ k
        rw [inf_iSupPatch]
        refine iSupPatch_le fun ⟨k, hk⟩ ↦ ?_
        exact le_iSup₂ (f := fun x _ ↦ j ⊓ x) k hk }

/-- The inclusion `PatchFrame L → Nucleus L` is a frame homomorphism (so `PatchFrame L` embeds as
a subframe of `Nucleus L`). -/
def toNucleusHom : FrameHom (PatchFrame L) (Nucleus L) where
  toFun := toNucleus
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := by
    refine le_antisymm ?_ (sSup_le fun _ ⟨k, hk, hke⟩ ↦ hke ▸ (le_sSup hk))
    exact iSupPatch_toNucleus_le fun ⟨k, hk⟩ ↦ le_sSup ⟨k, hk, rfl⟩

@[simp, grind =] lemma toNucleusHom_apply (j : PatchFrame L) :
    toNucleusHom j = j.toNucleus := rfl

/-- `PatchFrame.toNucleusHom` is injective. -/
theorem toNucleusHom_injective : Function.Injective (toNucleusHom (L := L)) :=
  toNucleus_injective

end PatchFrame

end PatchFrameStructure

/-! ### Basic nuclei ordering -/

section BasicOrdering

universe w u

variable {L : Type u} [Order.Frame L]

/-- The basic nuclei ordering relative to a family `B : ι → L`: `j ≤_K k` if `j (B i) ≤ k (B i)`
for every basic index `i : ι`. -/
def BasicNucleiLe {ι : Type*} (B : ι → L) (j k : Nucleus L) : Prop :=
  ∀ i : ι, j (B i) ≤ k (B i)

/-- Unfolding characterization of `BasicNucleiLe`. -/
theorem basicNucleiLe_def {ι : Type*} (B : ι → L) (j k : Nucleus L) :
    BasicNucleiLe B j k = ∀ i : ι, j (B i) ≤ k (B i) := rfl

@[simp, grind =]
theorem basicNucleiLe_iff {ι : Type*} (B : ι → L) (j k : Nucleus L) :
    BasicNucleiLe B j k ↔ ∀ i : ι, j (B i) ≤ k (B i) := Iff.rfl

/-- On a frame with a `w`-small basis `B` closed under finite joins, the basic nuclei ordering
`BasicNucleiLe B` is logically equivalent to the pointwise ordering on Scott continuous nuclei
`PatchFrame L`. -/
theorem basicNucleiLe_iff_le {ι : Type w} {B : ι → L}
    (hB : IsBasis B) (hjoin : IsFiniteJoinClosed B) (j k : PatchFrame L) :
    BasicNucleiLe B j.toNucleus k.toNucleus ↔ j ≤ k := by
  refine ⟨fun h u ↦ ?_, fun h i ↦ h (B i)⟩
  obtain ⟨hdir, hu⟩ := isSmallDirected_below_of_isBasis hB hjoin u
  rw [hu, map_iSup_of_scottContinuous j.scottContinuous hdir,
    map_iSup_of_scottContinuous k.scottContinuous hdir]
  exact iSup_mono fun i ↦ h i.1

end BasicOrdering

end Papers.arxiv_2301_04728
