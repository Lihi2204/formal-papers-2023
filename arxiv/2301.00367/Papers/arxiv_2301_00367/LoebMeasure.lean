module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Hrbacek, Mikhail G. Katz,
   "Constructing nonstandard hulls and Loeb measures in internal set theories",
   arXiv:2301.00367, https://arxiv.org/abs/2301.00367, DOI: https://doi.org/10.1017/bsl.2022.43.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.CountablyIncomplete
public import PaperLib.ModelTheory.Saturation.TopologicalMonad
public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.SetAlgebra

import PaperLib.Order.Filter.FubiniSum
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Real

/-!
# Loeb Measures via Ultrapowers and Countably Incomplete Idealization

Formalization of the Loeb measure construction from Subsection 4.5 of Hrbacek
and Katz (`arXiv:2301.00367`), together with counterexamples and sharp repairs for Proposition 4.12.

## Main declarations

- `Papers.arxiv_2301_00367.InternalFinAddMeasure`: indexed internal finitely-additive measure
  spaces with pullback `comap`.
- `Papers.arxiv_2301_00367.loebCarrier`, `loebCyl`, `loebAlgebra`, `loebAddContent`: Loeb
  carrier $[\Omega]$, cylinders $[X]$, algebra $\mathcal{B}$, and content $m$.
- `Papers.arxiv_2301_00367.loebAddContent_iUnion_eq_tsum`,
  `loebAddContent_isSigmaSubadditive`: Lemma 4.9 and $\sigma$-subadditivity.
- `Papers.arxiv_2301_00367.loebSigmaAlgebra`, `loebPreMeasure`, `loebMeasure`,
  `exists_iUnion_loebAlgebra_superset_lt`: $\overline{\mathcal{B}}$, $\overline{m}$, $\widehat{m}$,
  and outer approximation.
- `Papers.arxiv_2301_00367.prop_embedding_literal_counterexample`,
  `prop_embedding_completed_counterexample`: refutations for Proposition 4.12 on $\mathcal{B}_z$
  and $\widehat{\mathcal{B}}_z$.
- `Papers.arxiv_2301_00367.loebAlgebraEmbed`, `truthTable`, `range_truthTable_eq`,
  `loebSigmaAlgebraEmbed`, `loebSigmaAlgebraEmbedding`, `loebMeasureAlgebraSetoid`,
  `LoebMeasureAlgebra`, `loebMeasureAlgebraEmbed`, `loebMeasureAlgebraEmbedding`: injective
  homomorphisms on $\mathcal{B}$, $\overline{\mathcal{B}}$, and $\widehat{\mathcal{B}}/\mathcal{N}$
  sending $[X]_w \mapsto [X \circ h]_z$ and preserving $\overline{m}$ / $\widehat{m}$ when
  $\sigma$-finite.

## Source correspondence & formalization notes

- `main.tex` (`arXiv:2301.00367`, §4.5, lines 995–1111).
- Proposition 4.12 (`main.tex:1080–1110`) fails for $\mathbb{S}_w \subsetneq \mathbb{S}_z$ (both on
  $\mathcal{B}_z$ and $\widehat{\mathcal{B}}_z$, via `prop_embedding_literal_counterexample` and
  `prop_embedding_completed_counterexample`). The sharp repairs `loebAlgebraEmbed`,
  `loebSigmaAlgebraEmbedding`, and `loebMeasureAlgebraEmbedding` give injective homomorphisms
  sending $[X]_w \mapsto [X \circ h]_z$ and preserving $\overline{m}$ / $\widehat{m}$ when
  $\sigma$-finite.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Function Topology

namespace Papers.arxiv_2301_00367

universe u v w

/-! ### Internal Finitely-Additive Measure Spaces -/

/-- An indexed internal finitely-additive measure space $(\Omega_i, \mathcal{A}_i, \mu_i)_{i \in I}$
with $\Omega_i \subseteq O$ and values in $\mathbb{R}_{\ge 0}\infty$. -/
@[ext]
structure InternalFinAddMeasure (O : Type u) (I : Type v) where
  /-- Ambient internal sample set $\Omega_i \subseteq O$ at index $i$. -/
  Ω : I → Set O
  /-- Internal algebra of measurable subsets $\mathcal{A}_i \subseteq \mathcal{P}(\Omega_i)$. -/
  algebra : I → Set (Set O)
  /-- Every set in $\mathcal{A}_i$ is a subset of $\Omega_i$. -/
  subset_Ω : ∀ i, ∀ X ∈ algebra i, X ⊆ Ω i
  /-- The empty set belongs to $\mathcal{A}_i$. -/
  empty_mem : ∀ i, ∅ ∈ algebra i
  /-- The full sample set $\Omega_i$ belongs to $\mathcal{A}_i$. -/
  Ω_mem : ∀ i, Ω i ∈ algebra i
  /-- $\mathcal{A}_i$ is closed under binary intersection. -/
  inter_mem : ∀ i, ∀ X ∈ algebra i, ∀ Y ∈ algebra i, X ∩ Y ∈ algebra i
  /-- $\mathcal{A}_i$ is closed under relative complement in $\Omega_i$. -/
  sdiff_mem : ∀ i, ∀ X ∈ algebra i, Ω i \ X ∈ algebra i
  /-- Internal finitely-additive content $\mu_i : \mathcal{P}(O) \to [0, \infty]$. -/
  μ : I → Set O → ℝ≥0∞
  /-- Measure of the empty set is zero. -/
  μ_empty : ∀ i, μ i ∅ = 0
  /-- Finite additivity of $\mu_i$ on disjoint pairs in $\mathcal{A}_i$. -/
  μ_union : ∀ i, ∀ X ∈ algebra i, ∀ Y ∈ algebra i, Disjoint X Y →
    μ i (X ∪ Y) = μ i X + μ i Y

namespace InternalFinAddMeasure

variable {O : Type u} {I : Type v} {J : Type w} (M : InternalFinAddMeasure O I)

/-- Closure of `M.algebra i` under binary union. -/
theorem union_mem {i : I} {X Y : Set O} (hX : X ∈ M.algebra i) (hY : Y ∈ M.algebra i) :
    X ∪ Y ∈ M.algebra i := by
  rw [show X ∪ Y = M.Ω i \ ((M.Ω i \ X) ∩ (M.Ω i \ Y)) by
    ext o; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    exact ⟨fun ho ↦ ⟨ho.elim (fun h ↦ M.subset_Ω i X hX h) (fun h ↦ M.subset_Ω i Y hY h),
      fun ⟨h1, h2⟩ ↦ ho.elim h1.2 h2.2⟩, fun ⟨hoΩ, hnot⟩ ↦ (Classical.em (o ∈ X)).elim
        Or.inl fun h ↦ Or.inr (by_contra fun hY' ↦ hnot ⟨⟨hoΩ, h⟩, ⟨hoΩ, hY'⟩⟩)⟩]
  exact M.sdiff_mem i _ (M.inter_mem i _ (M.sdiff_mem i X hX) _ (M.sdiff_mem i Y hY))

/-- Closure of `M.algebra i` under set difference. -/
theorem sdiff_mem' {i : I} {X Y : Set O} (hX : X ∈ M.algebra i) (hY : Y ∈ M.algebra i) :
    X \ Y ∈ M.algebra i := by
  rw [show X \ Y = X ∩ (M.Ω i \ Y) by
    ext o; simp only [Set.mem_sdiff, Set.mem_inter_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, M.subset_Ω i X hX h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩]
  exact M.inter_mem i X hX _ (M.sdiff_mem i Y hY)

/-- Pullback of an internal finitely-additive measure space along a map `h : J → I`. -/
def comap (h : J → I) : InternalFinAddMeasure O J :=
  ⟨fun j ↦ M.Ω (h j), fun j ↦ M.algebra (h j), fun j ↦ M.subset_Ω (h j),
   fun j ↦ M.empty_mem (h j), fun j ↦ M.Ω_mem (h j), fun j ↦ M.inter_mem (h j),
   fun j ↦ M.sdiff_mem (h j), fun j ↦ M.μ (h j), fun j ↦ M.μ_empty (h j),
   fun j ↦ M.μ_union (h j)⟩

@[simp]
lemma comap_Ω (h : J → I) (j : J) : (M.comap h).Ω j = M.Ω (h j) := by rfl

@[simp]
lemma comap_algebra (h : J → I) (j : J) : (M.comap h).algebra j = M.algebra (h j) := by rfl

@[simp]
lemma comap_μ (h : J → I) (j : J) : (M.comap h).μ j = M.μ (h j) := by rfl

end InternalFinAddMeasure

/-! ### Standard Part on `ℝ≥0∞` and Countably Incomplete Utilities -/

section ENNRealAndUltrafilterHelpers

/-- Every germ in `ℝ≥0∞` is nearstandard because `ℝ≥0∞` is compact. -/
theorem mem_nearstandard_ennreal {I : Type v} (U : Ultrafilter I)
    (x : Filter.Germ (U : Filter I) ℝ≥0∞) : x ∈ U.nearstandard ℝ≥0∞ := by
  obtain ⟨r, -, hr⟩ := isCompact_univ.forall_mem_starSet_exists_mem_monadSet U x (by simp)
  exact U.mem_nearstandard_of_mem_monadSet hr

/-- The standard part map `Ultrafilter.st` on `ℝ≥0∞` is additive. -/
theorem st_add_ennreal {I : Type v} (U : Ultrafilter I)
    (x y : Filter.Germ (U : Filter I) ℝ≥0∞) : U.st (x + y) = U.st x + U.st y := by
  induction x using Filter.Germ.inductionOn with
  | h fx => induction y using Filter.Germ.inductionOn with
    | h fy =>
      have ht : ∀ f : I → ℝ≥0∞, Filter.Tendsto f (U : Filter I)
          (𝓝 (U.st (f : Filter.Germ (U : Filter I) ℝ≥0∞))) := fun f ↦
        (U.coe_mem_monadSet_iff_tendsto_nhds f).mp
          (U.st_mem_monadSet (mem_nearstandard_ennreal U _))
      exact U.st_of_mem_monadSet ((U.coe_mem_monadSet_iff_tendsto_nhds _).mpr ((ht fx).add (ht fy)))

/-- Pushing forward along `h : J → I` reflects countable incompleteness of ultrafilters. -/
theorem isCountablyIncomplete_of_map {I : Type v} {J : Type w} {U : Ultrafilter J} {h : J → I}
    (hmap : ((U.map h : Ultrafilter I) : Filter I).IsCountablyIncomplete) :
    (U : Filter J).IsCountablyIncomplete := by
  obtain ⟨S, hSmem, hSinter⟩ :=
    Ultrafilter.isCountablyIncomplete_iff_exists_seq_iInter_eq_empty.mp hmap
  exact Ultrafilter.isCountablyIncomplete_iff_exists_seq_iInter_eq_empty.mpr
    ⟨fun k ↦ h ⁻¹' (S k), fun k ↦ Ultrafilter.mem_map.mp (hSmem k),
      by rw [← Set.preimage_iInter, hSinter, Set.preimage_empty]⟩

/-- Every countably incomplete ultrafilter on `ℕ` refines `Filter.atTop`. -/
theorem isCountablyIncomplete_nat_le_atTop {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ).IsCountablyIncomplete) : (U : Filter ℕ) ≤ Filter.atTop := by
  rw [Filter.le_def]; intro s hs
  obtain ⟨k, hk⟩ := Filter.mem_atTop_sets.mp hs
  by_contra hnot
  have hex : ∀ m : ℕ, {n : ℕ | n < m} ∈ U → ∃ a : ℕ, ({a} : Set ℕ) ∈ U := fun m hm ↦ by
    induction m with
    | zero => simp at hm
    | succ m ih =>
      have hsplit : {n : ℕ | n < m + 1} = {n : ℕ | n < m} ∪ ({m} : Set ℕ) := by
        ext n; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; omega
      exact (Ultrafilter.union_mem_iff.mp (hsplit ▸ hm)).elim ih fun hm' ↦ ⟨m, hm'⟩
  obtain ⟨m, hm⟩ := hex k (Filter.mem_of_superset (U.compl_mem_iff_notMem.mpr hnot)
    fun n hn ↦ not_le.mp fun hle ↦ hn (hk n hle))
  exact Filter.not_isCountablyIncomplete_pure m ((le_antisymm (le_pure_iff.mpr hm) fun _ hs ↦
    let ⟨_, hxm, hxs⟩ := Filter.nonempty_of_mem (Filter.inter_mem hm hs)
    (Set.mem_singleton_iff.mp hxm) ▸ hxs) ▸ hU)

end ENNRealAndUltrafilterHelpers

/-! ### Loeb Carrier, Algebra, and Standard Finitely-Additive Content -/

section LoebAlgebraAndContent

variable {O : Type u} {I : Type v}

/-- The Loeb carrier $[\Omega] = \{ x \in {}^*O \mid x \in_{\mathrm{int}} [\Omega_i] \}$. -/
@[expose] def loebCarrier (U : Ultrafilter I) (M : InternalFinAddMeasure O I) : Type (max u v) :=
  { x : Filter.Germ (U : Filter I) O //
    Filter.Germ.LiftRel (· ∈ ·) x (M.Ω : Filter.Germ (U : Filter I) (Set O)) }

namespace loebCarrier

variable {U : Ultrafilter I} {M : InternalFinAddMeasure O I}

/-- Underlying germ in `Filter.Germ (U : Filter I) O` of a point of `loebCarrier U M`. -/
def val (x : loebCarrier U M) : Filter.Germ (U : Filter I) O := x.1

/-- Definitional characterization of `loebCarrier.val`. -/
lemma val_def (x : loebCarrier U M) : val x = x.1 := by rfl

/-- Every point of `loebCarrier U M` internally belongs to `[M.Ω]`. -/
theorem mem_Ω (x : loebCarrier U M) :
    Filter.Germ.LiftRel (· ∈ ·) (val x) (M.Ω : Filter.Germ (U : Filter I) (Set O)) := x.2

/-- Constructor for `loebCarrier U M` from a germ internally in `[M.Ω]`. -/
def mk (x : Filter.Germ (U : Filter I) O)
    (hx : Filter.Germ.LiftRel (· ∈ ·) x (M.Ω : Filter.Germ (U : Filter I) (Set O))) :
    loebCarrier U M := ⟨x, hx⟩

@[simp]
lemma val_mk (x : Filter.Germ (U : Filter I) O)
    (hx : Filter.Germ.LiftRel (· ∈ ·) x (M.Ω : Filter.Germ (U : Filter I) (Set O))) :
    val (mk x hx) = x := by rfl

/-- Extensionality for `loebCarrier U M` in terms of underlying germs. -/
@[ext]
theorem ext {x y : loebCarrier U M} (h : val x = val y) : x = y := Subtype.ext h

/-- Induction principle on `loebCarrier U M` via representative functions `f : I → O`. -/
theorem inductionOn {p : loebCarrier U M → Prop} (x : loebCarrier U M)
    (h : ∀ (f : I → O) (hf : ∀ᶠ i in (U : Filter I), f i ∈ M.Ω i),
      p (mk (f : Filter.Germ (U : Filter I) O) hf)) : p x := by
  rcases x with ⟨g, hg⟩; induction g using Filter.Germ.inductionOn with | h f => exact h f hg

end loebCarrier

/-- The cylinder subset $[X] \subseteq [\Omega]$ associated to a family $X : I \to \mathcal{P}(O)$.
-/
def loebCyl (U : Ultrafilter I) (M : InternalFinAddMeasure O I) (X : I → Set O) :
    Set (loebCarrier U M) :=
  { x | Filter.Germ.LiftRel (· ∈ ·) (loebCarrier.val x) (X : Filter.Germ (U : Filter I) (Set O)) }

/-- Definitional unfolding of `loebCyl`. -/
lemma loebCyl_def (U : Ultrafilter I) (M : InternalFinAddMeasure O I) (X : I → Set O) :
    loebCyl U M X = { x | Filter.Germ.LiftRel (· ∈ ·) (loebCarrier.val x)
      (X : Filter.Germ (U : Filter I) (Set O)) } := by rfl

@[simp]
lemma mem_loebCyl_mk_iff {U : Ultrafilter I} {M : InternalFinAddMeasure O I}
    {f : I → O} {hf : ∀ᶠ i in (U : Filter I), f i ∈ M.Ω i} {X : I → Set O} :
    loebCarrier.mk (f : Filter.Germ (U : Filter I) O) hf ∈ loebCyl U M X ↔
      ∀ᶠ i in (U : Filter I), f i ∈ X i := by rfl

/-- Cylinder sets depend only on the $U$-germ of `X`. -/
theorem loebCyl_congr {U : Ultrafilter I} {M : InternalFinAddMeasure O I} {X Y : I → Set O}
    (hXY : ∀ᶠ i in (U : Filter I), X i = Y i) : loebCyl U M X = loebCyl U M Y := by
  ext x; induction x using loebCarrier.inductionOn with
  | h f _ =>
    simp only [mem_loebCyl_mk_iff]; exact Filter.eventually_congr (hXY.mono fun _ hi ↦ by rw [hi])

/-- Cylinder sets commute with binary intersection. -/
theorem loebCyl_inter (U : Ultrafilter I) (M : InternalFinAddMeasure O I) (X₁ X₂ : I → Set O) :
    loebCyl U M (fun i ↦ X₁ i ∩ X₂ i) = loebCyl U M X₁ ∩ loebCyl U M X₂ := by
  ext x; induction x using loebCarrier.inductionOn with
  | h f _ => simp only [mem_loebCyl_mk_iff (M := M), Set.mem_inter_iff]; exact Filter.eventually_and

/-- Cylinder sets commute with complement in `M.Ω`. -/
theorem loebCyl_sdiff (U : Ultrafilter I) (M : InternalFinAddMeasure O I) (X : I → Set O) :
    loebCyl U M (fun i ↦ M.Ω i \ X i) = (loebCyl U M X)ᶜ := by
  ext x; induction x using loebCarrier.inductionOn with
  | h f hf =>
    simp only [mem_loebCyl_mk_iff, Set.mem_compl_iff, Set.mem_sdiff]
    rw [← Ultrafilter.eventually_not]; exact ⟨fun h ↦ h.mono fun _ hi ↦ hi.2, fun h ↦ hf.and h⟩

/-- Cylinder sets commute with binary union. -/
theorem loebCyl_union (U : Ultrafilter I) (M : InternalFinAddMeasure O I) (X₁ X₂ : I → Set O) :
    loebCyl U M (fun i ↦ X₁ i ∪ X₂ i) = loebCyl U M X₁ ∪ loebCyl U M X₂ := by
  ext x; induction x using loebCarrier.inductionOn with
  | h f _ => simp only [mem_loebCyl_mk_iff (M := M), Set.mem_union]; exact Ultrafilter.eventually_or

/-- The cylinder of the constant empty family is empty. -/
@[simp]
theorem loebCyl_empty (U : Ultrafilter I) (M : InternalFinAddMeasure O I) :
    loebCyl U M (fun _ ↦ ∅) = ∅ := by
  ext x; induction x using loebCarrier.inductionOn with
  | h f _ =>
    simp [mem_loebCyl_mk_iff (M := M), (Filter.NeBot.ne inferInstance : (U : Filter I) ≠ ⊥)]

/-- The cylinder of `M.Ω` is `Set.univ`. -/
@[simp]
theorem loebCyl_univ (U : Ultrafilter I) (M : InternalFinAddMeasure O I) :
    loebCyl U M M.Ω = Set.univ := by
  ext x; induction x using loebCarrier.inductionOn with
  | h f hf => simpa [mem_loebCyl_mk_iff (M := M)] using hf

/-- Inclusion of cylinders `[X₁] ⊆ [X₂]` is equivalent to $U$-a.e. inclusion when
`X₁ i ⊆ M.Ω i` $U$-almost everywhere. -/
theorem loebCyl_subset_iff {U : Ultrafilter I} {M : InternalFinAddMeasure O I}
    {X₁ X₂ : I → Set O} (h₁ : ∀ᶠ i in (U : Filter I), X₁ i ⊆ M.Ω i) :
    loebCyl U M X₁ ⊆ loebCyl U M X₂ ↔ ∀ᶠ i in (U : Filter I), X₁ i ⊆ X₂ i := by
  classical
  refine ⟨fun hsub ↦ by_contra fun hnot ↦ ?_, fun hsub x hx ↦ ?_⟩
  · have hdiff : ∀ᶠ i in (U : Filter I), ∃ o : O, o ∈ X₁ i ∧ o ∉ X₂ i :=
      (Ultrafilter.eventually_not.mpr hnot).mono fun _ hi ↦ Set.not_subset.mp hi
    obtain ⟨_, o₀, _⟩ := Filter.nonempty_of_mem hdiff
    choose f hf using fun i ↦ show ∃ o : O,
        (∃ y : O, y ∈ X₁ i ∧ y ∉ X₂ i) → o ∈ X₁ i ∧ o ∉ X₂ i from
      if hi : ∃ y : O, y ∈ X₁ i ∧ y ∉ X₂ i then ⟨hi.choose, fun _ ↦ hi.choose_spec⟩
      else ⟨o₀, fun h' ↦ (hi h').elim⟩
    have hfX₁ := hdiff.mono fun i hi ↦ (hf i hi).1
    exact (Ultrafilter.eventually_not.mp (hdiff.mono fun i hi ↦ (hf i hi).2))
      (mem_loebCyl_mk_iff.mp (hsub (mem_loebCyl_mk_iff.mpr hfX₁ :
        loebCarrier.mk (f : Filter.Germ (U : Filter I) O)
          ((hfX₁.and h₁).mono fun _ ⟨hfx, hsubΩ⟩ ↦ hsubΩ hfx) ∈ _)))
  · induction x using loebCarrier.inductionOn with
    | h f hf => rw [mem_loebCyl_mk_iff] at hx ⊢; exact (hx.and hsub).mono fun _ ⟨hfx, hi⟩ ↦ hi hfx

/-- Equality of cylinders `[X₁] = [X₂]` is equivalent to $U$-a.e. equality when
`X₁` and `X₂` are $U$-almost everywhere subsets of `M.Ω`. -/
theorem loebCyl_eq_iff {U : Ultrafilter I} {M : InternalFinAddMeasure O I}
    {X₁ X₂ : I → Set O} (h₁ : ∀ᶠ i in (U : Filter I), X₁ i ⊆ M.Ω i)
    (h₂ : ∀ᶠ i in (U : Filter I), X₂ i ⊆ M.Ω i) :
    loebCyl U M X₁ = loebCyl U M X₂ ↔ ∀ᶠ i in (U : Filter I), X₁ i = X₂ i := by
  rw [Set.Subset.antisymm_iff, loebCyl_subset_iff h₁, loebCyl_subset_iff h₂,
    ← Filter.eventually_and]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ Set.Subset.antisymm_iff.symm)

/-- Disjointness of cylinders `[X₁]` and `[X₂]` is equivalent to $U$-a.e. disjointness when
`X₁` is $U$-almost everywhere a subset of `M.Ω`. -/
theorem loebCyl_disjoint_iff {U : Ultrafilter I} {M : InternalFinAddMeasure O I}
    {X₁ X₂ : I → Set O} (h₁ : ∀ᶠ i in (U : Filter I), X₁ i ⊆ M.Ω i) :
    Disjoint (loebCyl U M X₁) (loebCyl U M X₂) ↔
      ∀ᶠ i in (U : Filter I), Disjoint (X₁ i) (X₂ i) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← loebCyl_inter, ← loebCyl_empty U M,
    loebCyl_eq_iff (h₁.mono fun _ hi ↦ Set.inter_subset_left.trans hi)
      (Filter.Eventually.of_forall fun _ ↦ Set.empty_subset _)]
  exact Filter.eventually_congr
    (Filter.Eventually.of_forall fun _ ↦ Set.disjoint_iff_inter_eq_empty.symm)

/-- The Loeb algebra $\mathcal{B} = \{ [X] \mid \forall^U i,\, X_i \in \mathcal{A}_i \}$. -/
def loebAlgebra (U : Ultrafilter I) (M : InternalFinAddMeasure O I) :
    Set (Set (loebCarrier U M)) :=
  { S | ∃ X : I → Set O, (∀ᶠ i in (U : Filter I), X i ∈ M.algebra i) ∧ S = loebCyl U M X }

/-- Definitional unfolding of `loebAlgebra`. -/
lemma loebAlgebra_def (U : Ultrafilter I) (M : InternalFinAddMeasure O I) :
    loebAlgebra U M =
      { S | ∃ X : I → Set O, (∀ᶠ i in (U : Filter I), X i ∈ M.algebra i) ∧ S = loebCyl U M X } :=
  by rfl

/-- Membership characterization for `loebAlgebra U M`. -/
lemma mem_loebAlgebra_iff {U : Ultrafilter I} {M : InternalFinAddMeasure O I}
    {S : Set (loebCarrier U M)} :
    S ∈ loebAlgebra U M ↔
      ∃ X : I → Set O, (∀ᶠ i in (U : Filter I), X i ∈ M.algebra i) ∧ S = loebCyl U M X := by rfl

/-- Every family eventually in `M.algebra` generates a set in `loebAlgebra U M`. -/
theorem loebCyl_mem_loebAlgebra {U : Ultrafilter I} {M : InternalFinAddMeasure O I}
    {X : I → Set O} (hX : ∀ᶠ i in (U : Filter I), X i ∈ M.algebra i) :
    loebCyl U M X ∈ loebAlgebra U M := ⟨X, hX, rfl⟩

/-- `loebAlgebra U M` is a set algebra on `loebCarrier U M`. -/
theorem isSetAlgebra_loebAlgebra (U : Ultrafilter I) (M : InternalFinAddMeasure O I) :
    MeasureTheory.IsSetAlgebra (loebAlgebra U M) where
  empty_mem := ⟨fun _ ↦ ∅, Filter.Eventually.of_forall M.empty_mem, (loebCyl_empty U M).symm⟩
  compl_mem := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨fun i ↦ M.Ω i \ X i, hX.mono fun i hi ↦ M.sdiff_mem i (X i) hi,
      (loebCyl_sdiff U M X).symm⟩
  union_mem := by
    rintro _ _ ⟨X₁, hX₁, rfl⟩ ⟨X₂, hX₂, rfl⟩
    exact ⟨fun i ↦ X₁ i ∪ X₂ i, (hX₁.and hX₂).mono fun _ ⟨h1, h2⟩ ↦ M.union_mem h1 h2,
      (loebCyl_union U M X₁ X₂).symm⟩

/-- `loebAlgebra U M` is a $\pi$-system. -/
theorem isPiSystem_loebAlgebra (U : Ultrafilter I) (M : InternalFinAddMeasure O I) :
    IsPiSystem (loebAlgebra U M) := fun _ hs _ ht _ ↦ (isSetAlgebra_loebAlgebra U M).inter_mem hs ht

private noncomputable def loebAddContentFun (U : Ultrafilter I) (M : InternalFinAddMeasure O I)
    (S : Set (loebCarrier U M)) : ℝ≥0∞ := by
  classical
  exact if hS : ∃ X : I → Set O, (∀ᶠ i in (U : Filter I), X i ∈ M.algebra i) ∧ S = loebCyl U M X
    then U.st ((fun i ↦ M.μ i (hS.choose i)) : Filter.Germ (U : Filter I) ℝ≥0∞) else 0

private lemma loebAddContentFun_loebCyl {U : Ultrafilter I} {M : InternalFinAddMeasure O I}
    {X : I → Set O} (hX : ∀ᶠ i in (U : Filter I), X i ∈ M.algebra i) :
    loebAddContentFun U M (loebCyl U M X) =
      U.st ((fun i ↦ M.μ i (X i)) : Filter.Germ (U : Filter I) ℝ≥0∞) := by
  classical
  have hS : ∃ Y : I → Set O,
      (∀ᶠ i in (U : Filter I), Y i ∈ M.algebra i) ∧ loebCyl U M X = loebCyl U M Y := ⟨X, hX, rfl⟩
  rw [loebAddContentFun, dite_eq_left_of_eq_true (eq_true hS)]
  have hY := (of_eq_true (eq_true hS)).choose_spec
  have hae : ∀ᶠ i in (U : Filter I), (of_eq_true (eq_true hS)).choose i = X i :=
    (loebCyl_eq_iff (hY.1.mono fun i hi ↦ M.subset_Ω i _ hi)
      (hX.mono fun i hi ↦ M.subset_Ω i _ hi)).mp hY.2.symm
  exact congrArg U.st (Filter.Germ.coe_eq.mpr (hae.mono fun i hi ↦ congrArg (M.μ i) hi))

/-- The standard finitely-additive Loeb content $m([X]) = \mathrm{st}(\mu(X))$ on `loebAlgebra U M`.
-/
noncomputable def loebAddContent (U : Ultrafilter I) (M : InternalFinAddMeasure O I) :
    MeasureTheory.AddContent ℝ≥0∞ (loebAlgebra U M) :=
  (isSetAlgebra_loebAlgebra U M).isSetRing.addContent_of_union (loebAddContentFun U M)
    (by
      rw [← loebCyl_empty U M, loebAddContentFun_loebCyl (Filter.Eventually.of_forall M.empty_mem)]
      simp only [M.μ_empty]; exact U.st_const (0 : ℝ≥0∞))
    (by
      rintro _ _ ⟨X₁, hX₁, rfl⟩ ⟨X₂, hX₂, rfl⟩ hdisj
      have hdisj_ae := (loebCyl_disjoint_iff (hX₁.mono fun i hi ↦ M.subset_Ω i _ hi)).mp hdisj
      have hX₁₂ := (hX₁.and hX₂).mono fun _ ⟨h1, h2⟩ ↦ M.union_mem h1 h2
      rw [← loebCyl_union, loebAddContentFun_loebCyl hX₁₂, loebAddContentFun_loebCyl hX₁,
        loebAddContentFun_loebCyl hX₂, show ((fun i ↦ M.μ i (X₁ i ∪ X₂ i)) :
          Filter.Germ (U : Filter I) ℝ≥0∞) = ((fun i ↦ M.μ i (X₁ i)) :
            Filter.Germ (U : Filter I) ℝ≥0∞) + ((fun i ↦ M.μ i (X₂ i)) :
              Filter.Germ (U : Filter I) ℝ≥0∞) from Filter.Germ.coe_eq.mpr <|
          (hX₁.and (hX₂.and hdisj_ae)).mono fun i ⟨h1, h2, hd⟩ ↦ M.μ_union i _ h1 _ h2 hd,
        st_add_ennreal])

/-- Evaluation of `loebAddContent` on a cylinder `[X]` for `X` eventually in `M.algebra`. -/
@[simp]
theorem loebAddContent_loebCyl {U : Ultrafilter I} {M : InternalFinAddMeasure O I}
    {X : I → Set O} (hX : ∀ᶠ i in (U : Filter I), X i ∈ M.algebra i) :
    loebAddContent U M (loebCyl U M X) =
      U.st ((fun i ↦ M.μ i (X i)) : Filter.Germ (U : Filter I) ℝ≥0∞) :=
  loebAddContentFun_loebCyl hX

end LoebAlgebraAndContent

/-! ### Lemma 4.9 (Carathéodory's Condition), Premeasure, and Loeb Completion -/

section CaratheodoryAndCompletion

variable {O : Type u} {I : Type v}

/-- **Lemma 4.9** (`main.tex:1026–1050`): When `U` is countably incomplete, any countable pairwise
disjoint union of sets in `loebAlgebra U M` that lies in `loebAlgebra U M` reduces to a finite
union, and `loebAddContent U M` is $\sigma$-additive on it. -/
theorem loebAddContent_iUnion_eq_tsum {U : Ultrafilter I} {M : InternalFinAddMeasure O I}
    (hU : (U : Filter I).IsCountablyIncomplete) {A : ℕ → Set (loebCarrier U M)}
    (hA : ∀ k, A k ∈ loebAlgebra U M) (hdisj : Pairwise (Disjoint on A))
    (hUnion : (⋃ k, A k) ∈ loebAlgebra U M) :
    (∃ n : ℕ, (⋃ k, A k) = ⋃ k ≤ n, A k) ∧
      loebAddContent U M (⋃ k, A k) = ∑' k, loebAddContent U M (A k) := by
  classical
  choose X _ hXeq using fun k ↦ mem_loebAlgebra_iff.mp (hA k)
  obtain ⟨Y, hYalg, hYeq⟩ := hUnion
  have hfinite : ∃ n : ℕ, (⋃ k, A k) = ⋃ k ≤ n, A k := by
    by_contra hnot; push Not at hnot
    have hstep : ∀ n : ℕ, ∃ x : loebCarrier U M,
        x ∈ loebCyl U M Y ∧ ∀ k ≤ n, x ∉ loebCyl U M (X k) := fun n ↦ by
      obtain ⟨x, hxU, hxnU⟩ := Set.not_subset.mp fun hsub ↦ hnot n
        (Set.Subset.antisymm hsub (Set.iUnion₂_subset fun k _ ↦ Set.subset_iUnion A k))
      exact ⟨x, hYeq ▸ hxU, fun k hk hxk ↦ hxnU (Set.mem_iUnion₂.mpr ⟨k, hk, hXeq k ▸ hxk⟩)⟩
    have hR : ∀ n : ℕ, ∀ᶠ i in (U : Filter I), ∃ o : O, o ∈ Y i ∧ ∀ k ≤ n, o ∉ X k i := fun n ↦ by
      obtain ⟨x, hxY, hxX⟩ := hstep n
      induction x using loebCarrier.inductionOn with
      | h f hf =>
        rw [mem_loebCyl_mk_iff] at hxY
        have hall := (Filter.eventually_all_finset (Finset.range (n + 1))).mpr fun k hk ↦
          Ultrafilter.eventually_not.mpr (by
            simpa [mem_loebCyl_mk_iff] using hxX k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        exact (hxY.and hall).mono fun i ⟨hiY, hiX⟩ ↦
          ⟨f i, hiY, fun k hk ↦ hiX k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩
    obtain ⟨_, o₀, _⟩ := Filter.nonempty_of_mem (hR 0)
    have : Nonempty O := ⟨o₀⟩
    obtain ⟨g, hg⟩ := Ultrafilter.IsCountablyIncomplete.exists_forall_eventually_mem hU
      (fun k i ↦ Y i \ X k i)
      fun n ↦ (hR n).mono fun _ ⟨o, hoY, hoX⟩ ↦ ⟨o, fun k hk ↦ ⟨hoY, hoX k hk⟩⟩
    have hgY := (hg 0).mono fun _ hi ↦ hi.1
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hYeq.symm ▸ (mem_loebCyl_mk_iff.mpr hgY) :
      loebCarrier.mk (g : Filter.Germ (U : Filter I) O)
        ((hgY.and hYalg).mono fun i ⟨hiY, hiAlg⟩ ↦ M.subset_Ω i _ hiAlg hiY) ∈ ⋃ k, A k)
    exact Ultrafilter.empty_notMem (((mem_loebCyl_mk_iff.mp (hXeq k ▸ hxk)).and (hg k)).mono
      fun _ ⟨h1, _, h2⟩ ↦ h2 h1)
  refine ⟨hfinite, ?_⟩
  obtain ⟨n, hn⟩ := hfinite
  have hfin_sum : loebAddContent U M (⋃ k, A k) =
      ∑ k ∈ Finset.range (n + 1), loebAddContent U M (A k) := by
    rw [show (⋃ k, A k) = ⋃ k ∈ Finset.range (n + 1), A k by rw [hn]; ext x; simp]
    exact MeasureTheory.addContent_biUnion_eq (isSetAlgebra_loebAlgebra U M).isSetRing
      (fun k _ ↦ hA k) (fun i _ j _ hij ↦ hdisj hij)
  rw [hfin_sum, tsum_eq_sum fun k hk ↦ ?_]
  have hgt : n < k := Nat.lt_of_not_le fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  rw [show A k = ∅ by
    ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hxk
    obtain ⟨j, hjle, hxj⟩ := Set.mem_iUnion₂.mp (hn ▸ Set.mem_iUnion.mpr ⟨k, hxk⟩)
    exact Set.disjoint_left.mp (hdisj (Nat.ne_of_lt (Nat.lt_of_le_of_lt hjle hgt))) hxj hxk,
    MeasureTheory.addContent_empty]

/-- The standard finitely-additive Loeb content is $\sigma$-subadditive when `U` is countably
incomplete. -/
theorem loebAddContent_isSigmaSubadditive {U : Ultrafilter I} {M : InternalFinAddMeasure O I}
    (hU : (U : Filter I).IsCountablyIncomplete) : (loebAddContent U M).IsSigmaSubadditive :=
  MeasureTheory.isSigmaSubadditive_of_addContent_iUnion_eq_tsum
    (isSetAlgebra_loebAlgebra U M).isSetRing
    (fun _ hf hUf hdisj ↦ (loebAddContent_iUnion_eq_tsum hU hf hdisj hUf).2)

/-- The $\sigma$-algebra $\overline{\mathcal{B}}$ on `loebCarrier U M` generated by
`loebAlgebra U M`. -/
@[instance_reducible]
def loebSigmaAlgebra (U : Ultrafilter I) (M : InternalFinAddMeasure O I) :
    MeasurableSpace (loebCarrier U M) := MeasurableSpace.generateFrom (loebAlgebra U M)

/-- Definitional unfolding of `loebSigmaAlgebra`. -/
theorem loebSigmaAlgebra_def (U : Ultrafilter I) (M : InternalFinAddMeasure O I) :
    loebSigmaAlgebra U M = MeasurableSpace.generateFrom (loebAlgebra U M) := by rfl

/-- Scoped measurable-space instance on `loebCarrier U M` given by `loebSigmaAlgebra U M`. -/
scoped instance instMeasurableSpaceLoebCarrier (U : Ultrafilter I)
    (M : InternalFinAddMeasure O I) : MeasurableSpace (loebCarrier U M) := loebSigmaAlgebra U M

/-- Every set in `loebAlgebra U M` is measurable with respect to `loebSigmaAlgebra U M`. -/
theorem measurableSet_of_mem_loebAlgebra {U : Ultrafilter I} {M : InternalFinAddMeasure O I}
    {S : Set (loebCarrier U M)} (hS : S ∈ loebAlgebra U M) :
    MeasurableSet[loebSigmaAlgebra U M] S := MeasurableSpace.measurableSet_generateFrom hS

/-- The Carathéodory extension $\overline{m}$ of `loebAddContent U M` on `loebSigmaAlgebra U M`. -/
noncomputable def loebPreMeasure (U : Ultrafilter I) (M : InternalFinAddMeasure O I)
    (hU : (U : Filter I).IsCountablyIncomplete) :
    @MeasureTheory.Measure (loebCarrier U M) (loebSigmaAlgebra U M) :=
  (loebAddContent U M).measure (isSetAlgebra_loebAlgebra U M).isSetRing.isSetSemiring
    le_rfl (loebAddContent_isSigmaSubadditive hU)

/-- On every set `S ∈ loebAlgebra U M`, `loebPreMeasure` coincides with `loebAddContent`. -/
theorem loebPreMeasure_apply_eq {U : Ultrafilter I} {M : InternalFinAddMeasure O I}
    (hU : (U : Filter I).IsCountablyIncomplete) {S : Set (loebCarrier U M)}
    (hS : S ∈ loebAlgebra U M) : loebPreMeasure U M hU S = loebAddContent U M S :=
  MeasureTheory.AddContent.measure_eq (loebAddContent U M)
    (isSetAlgebra_loebAlgebra U M).isSetRing.isSetSemiring rfl
    (loebAddContent_isSigmaSubadditive hU) hS

/-- Value of `loebPreMeasure` on the full space `Set.univ`. -/
theorem loebPreMeasure_univ {U : Ultrafilter I} {M : InternalFinAddMeasure O I}
    (hU : (U : Filter I).IsCountablyIncomplete) :
    loebPreMeasure U M hU Set.univ =
      U.st ((fun i ↦ M.μ i (M.Ω i)) : Filter.Germ (U : Filter I) ℝ≥0∞) := by
  rw [loebPreMeasure_apply_eq hU (isSetAlgebra_loebAlgebra U M).univ_mem,
    ← loebCyl_univ U M, loebAddContent_loebCyl (Filter.Eventually.of_forall M.Ω_mem)]

/-- The completed Loeb measure $\widehat{m}$ on the $\sigma$-algebra $\widehat{\mathcal{B}}$ of
`NullMeasurableSet`s for `loebPreMeasure`. -/
noncomputable def loebMeasure (U : Ultrafilter I) (M : InternalFinAddMeasure O I)
    (hU : (U : Filter I).IsCountablyIncomplete) :
    @MeasureTheory.Measure
      (@MeasureTheory.NullMeasurableSpace (loebCarrier U M) (loebSigmaAlgebra U M)
        (loebPreMeasure U M hU))
      (@MeasureTheory.NullMeasurableSpace.instMeasurableSpace (loebCarrier U M)
        (loebSigmaAlgebra U M) (loebPreMeasure U M hU)) :=
  @MeasureTheory.Measure.completion (loebCarrier U M) (loebSigmaAlgebra U M)
    (loebPreMeasure U M hU)

/-- `loebMeasure` evaluates identically to `loebPreMeasure` on every subset. -/
theorem loebMeasure_apply {U : Ultrafilter I} {M : InternalFinAddMeasure O I}
    (hU : (U : Filter I).IsCountablyIncomplete) (S : Set (loebCarrier U M)) :
    loebMeasure U M hU S = loebPreMeasure U M hU S := by rfl

/-- Carathéodory outer approximation: any subset `E` of finite `loebPreMeasure` can be covered by a
countable union of sets in `loebAlgebra U M` of measure within `ε`. -/
theorem exists_iUnion_loebAlgebra_superset_lt {U : Ultrafilter I} {M : InternalFinAddMeasure O I}
    (hU : (U : Filter I).IsCountablyIncomplete) (E : Set (loebCarrier U M))
    (hE : loebPreMeasure U M hU E ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ f : ℕ → Set (loebCarrier U M),
      (∀ k, f k ∈ loebAlgebra U M) ∧ E ⊆ (⋃ k, f k) ∧
        loebPreMeasure U M hU (⋃ k, f k) < loebPreMeasure U M hU E + ε := by
  let m := loebSigmaAlgebra U M
  obtain ⟨T, hET, hTm, hTeq⟩ :=
    @MeasureTheory.exists_measurable_superset _ m (loebPreMeasure U M hU) E
  have hmc : loebPreMeasure U M hU T = (loebAddContent U M).measureCaratheodory
      (isSetAlgebra_loebAlgebra U M).isSetRing.isSetSemiring
      (loebAddContent_isSigmaSubadditive hU) T := by
    rw [loebPreMeasure, MeasureTheory.AddContent.measure]
    exact MeasureTheory.trim_measurableSet_eq _ hTm
  rw [MeasureTheory.AddContent.measureCaratheodory_eq_inducedOuterMeasure,
    MeasureTheory.inducedOuterMeasure, MeasureTheory.OuterMeasure.ofFunction_eq_iInf_mem _ _
      fun s hs ↦ MeasureTheory.extend_eq_top _ hs] at hmc
  have hlt := ENNReal.lt_add_right hE hε
  conv_lhs at hlt => rw [← hTeq, hmc]
  obtain ⟨f, hfmem, hfsub, hfltsum⟩ := by simpa only [iInf_lt_iff, exists_prop] using hlt
  have hsum_eq : (∑' k, MeasureTheory.extend
      (fun x (_ : x ∈ loebAlgebra U M) ↦ loebAddContent U M x) (f k)) =
      ∑' k, loebPreMeasure U M hU (f k) := tsum_congr fun k ↦ by
    rw [MeasureTheory.extend_eq _ (hfmem k), loebPreMeasure_apply_eq hU (hfmem k)]
  exact ⟨f, hfmem, hET.trans hfsub,
    (MeasureTheory.measure_iUnion_le (μ := loebPreMeasure U M hU) f).trans_lt (hsum_eq ▸ hfltsum)⟩

end CaratheodoryAndCompletion

/-! ### Proposition 4.12 (`embedding`): Counterexample and Sharp Repair -/

section PropositionEmbedding

private noncomputable def diracProbMeasureOnNat : InternalFinAddMeasure ℕ ℕ :=
  ⟨fun _ ↦ Set.univ, fun _ ↦ Set.univ, fun _ _ _ ↦ Set.subset_univ _, fun _ ↦ Set.mem_univ _,
   fun _ ↦ Set.mem_univ _, fun _ _ _ _ _ ↦ Set.mem_univ _, fun _ _ _ ↦ Set.mem_univ _,
   fun _ X ↦ by classical exact if 0 ∈ X then 1 else 0, fun _ ↦ by classical simp,
   fun _ X _ Y _ hdisj ↦ by
     classical by_cases hX : 0 ∈ X <;> by_cases hY : 0 ∈ Y
     · exact False.elim (Set.disjoint_left.mp hdisj hX hY)
     all_goals simp [hX, hY]⟩

private lemma exists_large_ultrafilter_split :
    ∃ (U_w : Ultrafilter ℕ) (J₀ : Type) (U_z : Ultrafilter (ℕ × J₀))
      (f_b : Set (ℕ → Set ℕ) → J₀ → ℕ),
      (U_w : Filter ℕ).IsCountablyIncomplete ∧ (U_z : Filter (ℕ × J₀)).IsCountablyIncomplete ∧
      U_z.map Prod.fst = U_w ∧
      ∀ b₁ b₂, (∀ᶠ p in (U_z : Filter (ℕ × J₀)), f_b b₁ p.2 = f_b b₂ p.2) → b₁ = b₂ := by
  classical
  obtain ⟨U_w, hUw⟩ := Ultrafilter.exists_isCountablyIncomplete_nat
  let B := Set (ℕ → Set ℕ); let J₀ := Σ s : Finset B, (s ↪ ℕ)
  let A : Finset B → Set J₀ := fun s ↦ { p : J₀ | s ⊆ p.1 }
  let F : Filter J₀ := Filter.generate (Set.range A)
  have hF : F.NeBot := Filter.generate_neBot_iff.mpr fun T hT hTfin ↦ by
    have hT' : ∀ s ∈ T, ∃ c : Finset B, A c = s := fun s hs ↦ hT hs
    let c : Set J₀ → Finset B := fun s ↦ if hs : s ∈ T then (hT' s hs).choose else ∅
    let S₀ : Finset B := hTfin.toFinset.biUnion c
    obtain ⟨_, ⟨eqv⟩⟩ := Finite.exists_equiv_fin S₀
    refine ⟨⟨S₀, eqv.toEmbedding.trans Fin.valEmbedding⟩, Set.mem_sInter.mpr fun s hs ↦ ?_⟩
    have hc : A (c s) = s := by
      simp only [c, dite_eq_left_of_eq_true (eq_true hs)]; exact (hT' s hs).choose_spec
    exact hc ▸ Finset.subset_biUnion_of_mem c (hTfin.mem_toFinset.mpr hs)
  let U_big : Ultrafilter J₀ := Ultrafilter.of F
  let U_z : Ultrafilter (ℕ × J₀) := U_w.fubiniProd U_big
  have hmap : U_z.map Prod.fst = U_w := Ultrafilter.map_fst_fubiniProd U_w U_big
  let f_b : B → J₀ → ℕ := fun b p ↦ if hb : b ∈ p.1 then p.2 ⟨b, hb⟩ else 0
  refine ⟨U_w, J₀, U_z, f_b, hUw, isCountablyIncomplete_of_map (hmap.symm ▸ hUw), hmap, ?_⟩
  intro b₁ b₂ hae
  have hae_big : ∀ᶠ q in (U_big : Filter J₀), f_b b₁ q = f_b b₂ q :=
    (Ultrafilter.map_snd_fubiniProd U_w U_big) ▸ Filter.eventually_map.mpr hae
  obtain ⟨⟨t, e⟩, ht, hfeq⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (Ultrafilter.of_le F (Filter.mem_generate_of_mem ⟨{b₁, b₂}, rfl⟩)) hae_big)
  have hb₁ : b₁ ∈ t := ht (Finset.mem_insert_self b₁ {b₂})
  have hb₂ : b₂ ∈ t := ht (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))
  exact congrArg Subtype.val (e.injective (by
    simpa only [f_b, dite_eq_left_of_eq_true (eq_true hb₁),
      dite_eq_left_of_eq_true (eq_true hb₂)] using Set.mem_ofPred_eq.mp hfeq))

private lemma diracProbMeasureOnNat_univ (U : Ultrafilter ℕ) :
    loebAddContent U diracProbMeasureOnNat Set.univ = 1 := by
  rw [← loebCyl_univ U diracProbMeasureOnNat,
    loebAddContent_loebCyl (Filter.Eventually.of_forall diracProbMeasureOnNat.Ω_mem),
    show ((fun n ↦ diracProbMeasureOnNat.μ n (diracProbMeasureOnNat.Ω n)) :
      Filter.Germ (U : Filter ℕ) ℝ≥0∞) = ((1 : ℝ≥0∞) : Filter.Germ (U : Filter ℕ) ℝ≥0∞) from
      Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ ↦ by
        classical simp [diracProbMeasureOnNat])]
  exact U.st_const (1 : ℝ≥0∞)

/-- **Literal Counterexample to Proposition 4.12 (`main.tex:1080–1110`)**: there exists a
probability internal finitely-additive measure space `M` on `ℕ`, countably incomplete ultrafilters
`U_w` on `ℕ` and `U_z` on a larger index type `J`, and a projection `h : J → ℕ` with
`U_z.map h = U_w` (corresponding to $\mathbb{S}_w \subseteq \mathbb{S}_z$) such that there is no
surjection (hence no isomorphism) from `loebAlgebra U_w M` onto `loebAlgebra U_z (M.comap h)`. -/
theorem prop_embedding_literal_counterexample :
    ∃ (M : InternalFinAddMeasure ℕ ℕ) (U_w : Ultrafilter ℕ) (J : Type)
      (U_z : Ultrafilter J) (h : J → ℕ),
      U_z.map h = U_w ∧ (U_w : Filter ℕ).IsCountablyIncomplete ∧
      (U_z : Filter J).IsCountablyIncomplete ∧ loebAddContent U_w M Set.univ = 1 ∧
      ¬ ∃ f : loebAlgebra U_w M → loebAlgebra U_z (M.comap h), Function.Surjective f := by
  classical
  obtain ⟨U_w, J₀, U_z, f_b, hUw, hUz, hmap, hfb_inj⟩ := exists_large_ultrafilter_split
  refine ⟨diracProbMeasureOnNat, U_w, ℕ × J₀, U_z, Prod.fst, hmap, hUw, hUz,
    diracProbMeasureOnNat_univ U_w, ?_⟩
  rintro ⟨f, hf⟩
  have hg_w_surj : Function.Surjective (fun X : ℕ → Set ℕ ↦
      (⟨loebCyl U_w diracProbMeasureOnNat X, loebCyl_mem_loebAlgebra
        (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)⟩ :
        loebAlgebra U_w diracProbMeasureOnNat)) := by rintro ⟨_, X, _, rfl⟩; exact ⟨X, rfl⟩
  have hg_z_inj : Function.Injective (fun b : Set (ℕ → Set ℕ) ↦
      (⟨loebCyl U_z (diracProbMeasureOnNat.comap Prod.fst) (fun p ↦ {f_b b p.2}),
        loebCyl_mem_loebAlgebra (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)⟩ :
        loebAlgebra U_z (diracProbMeasureOnNat.comap Prod.fst))) :=
    fun b₁ b₂ hEq ↦ hfb_inj b₁ b₂ <| ((loebCyl_eq_iff
      (Filter.Eventually.of_forall fun _ ↦ Set.subset_univ _)
      (Filter.Eventually.of_forall fun _ ↦ Set.subset_univ _)).mp
        (congrArg Subtype.val hEq)).mono fun _ hp ↦ Set.singleton_eq_singleton_iff.mp hp
  exact not_lt_of_ge ((Cardinal.mk_le_of_injective hg_z_inj).trans
    ((Cardinal.mk_le_of_surjective hf).trans (Cardinal.mk_le_of_surjective hg_w_surj)))
    (by simpa [Cardinal.mk_set] using Cardinal.cantor (Cardinal.mk (ℕ → Set ℕ)))

section RepairedEmbedding

variable {O : Type u} {I : Type v} {J : Type w}
  {M : InternalFinAddMeasure O I} {U_w : Ultrafilter I} {U_z : Ultrafilter J} {h : J → I}

private lemma eventually_comp_of_map (hw : U_w = U_z.map h) {p : I → Prop}
    (hp : ∀ᶠ i in (U_w : Filter I), p i) : ∀ᶠ j in (U_z : Filter J), p (h j) := by
  rw [hw] at hp; exact Ultrafilter.mem_map.mp hp

private lemma eventually_of_comp_map (hw : U_w = U_z.map h) {p : I → Prop}
    (hp : ∀ᶠ j in (U_z : Filter J), p (h j)) : ∀ᶠ i in (U_w : Filter I), p i := by
  rw [hw]; exact Ultrafilter.mem_map.mpr hp

private lemma exists_rep_loebCarrier (x : loebCarrier U_w M) :
    ∃ f : I → O, (f : Filter.Germ (U_w : Filter I) O) = loebCarrier.val x :=
  loebCarrier.inductionOn
    (p := fun z ↦ ∃ f : I → O, (f : Filter.Germ (U_w : Filter I) O) = loebCarrier.val z)
    x fun f _ ↦ ⟨f, rfl⟩

/-- Canonical injective lift `loebCarrier U_w M → loebCarrier U_z (M.comap h)` induced by
`U_w = U_z.map h`. -/
noncomputable def pullbackCarrier (hw : U_w = U_z.map h) (x : loebCarrier U_w M) :
    loebCarrier U_z (M.comap h) :=
  let f := (exists_rep_loebCarrier x).choose
  loebCarrier.mk ((fun j ↦ f (h j)) : Filter.Germ (U_z : Filter J) O)
    (eventually_comp_of_map hw (p := fun i ↦ f i ∈ M.Ω i) (by
      have hmem := loebCarrier.mem_Ω x
      rwa [← (exists_rep_loebCarrier x).choose_spec] at hmem))

/-- Evaluating `pullbackCarrier` on a coerced representative `f : I → O`. -/
theorem pullbackCarrier_mk (hw : U_w = U_z.map h) (f : I → O)
    (hf : ∀ᶠ i in (U_w : Filter I), f i ∈ M.Ω i) :
    loebCarrier.val (pullbackCarrier hw (loebCarrier.mk (f : Filter.Germ (U_w : Filter I) O) hf)) =
      ((fun j ↦ f (h j)) : Filter.Germ (U_z : Filter J) O) :=
  Filter.Germ.coe_eq.mpr (eventually_comp_of_map hw (Filter.Germ.coe_eq.mp
    (exists_rep_loebCarrier
      (loebCarrier.mk (f : Filter.Germ (U_w : Filter I) O) hf)).choose_spec))

/-- `pullbackCarrier` reflects cylinder membership. -/
theorem pullbackCarrier_mem_loebCyl_iff (hw : U_w = U_z.map h) (x : loebCarrier U_w M)
    (X : I → Set O) :
    pullbackCarrier hw x ∈ loebCyl U_z (M.comap h) (X ∘ h) ↔ x ∈ loebCyl U_w M X := by
  induction x using loebCarrier.inductionOn with
  | h f hf =>
    rw [loebCyl_def, Set.mem_ofPred_eq, pullbackCarrier_mk hw f hf]
    change (∀ᶠ j in (U_z : Filter J), f (h j) ∈ X (h j)) ↔ _
    rw [mem_loebCyl_mk_iff, hw]; exact Ultrafilter.mem_map

/-- `pullbackCarrier` is injective. -/
theorem pullbackCarrier_injective (hw : U_w = U_z.map h) :
    Function.Injective (pullbackCarrier (M := M) hw) := by
  intro x₁ x₂ hEq
  induction x₁ using loebCarrier.inductionOn with
  | h f₁ hf₁ => induction x₂ using loebCarrier.inductionOn with
    | h f₂ hf₂ =>
      have hval := congrArg loebCarrier.val hEq
      rw [pullbackCarrier_mk hw f₁ hf₁, pullbackCarrier_mk hw f₂ hf₂] at hval
      exact loebCarrier.ext (Filter.Germ.coe_eq.mpr
        (eventually_of_comp_map hw (Filter.Germ.coe_eq.mp hval)))

/-- **Completed-$\sigma$-Algebra Counterexample to Proposition 4.12 (`main.tex:1080–1110`)**:
there exists a probability internal finitely-additive measure space `M` on `ℕ`, countably
incomplete ultrafilters `U_w` on `ℕ` and `U_z` on a larger index type `J`, and `h : J → ℕ` with
`U_z.map h = U_w`, such that no $\sigma$-homomorphism from the completed Loeb $\sigma$-algebra
`NullMeasurableSet _ (loebPreMeasure U_w M hUw)` to
`NullMeasurableSet _ (loebPreMeasure U_z (M.comap h) hUz)` can send every cylinder `[X]_w` to
`[X ∘ h]_z`. -/
theorem prop_embedding_completed_counterexample :
    ∃ (M : InternalFinAddMeasure ℕ ℕ) (U_w : Ultrafilter ℕ)
      (hUw : (U_w : Filter ℕ).IsCountablyIncomplete) (J : Type) (U_z : Ultrafilter J)
      (hUz : (U_z : Filter J).IsCountablyIncomplete) (h : J → ℕ),
      U_z.map h = U_w ∧
      loebAddContent U_w M Set.univ = 1 ∧
      ¬ ∃ H : { B : Set (loebCarrier U_w M) //
          MeasureTheory.NullMeasurableSet B (loebPreMeasure U_w M hUw) } →
          { B : Set (loebCarrier U_z (M.comap h)) //
            MeasureTheory.NullMeasurableSet B (loebPreMeasure U_z (M.comap h) hUz) },
        (∀ B, (H ⟨B.1ᶜ, B.2.compl⟩).1 = (H B).1ᶜ) ∧
        (∀ B : ℕ → { B : Set (loebCarrier U_w M) //
            MeasureTheory.NullMeasurableSet B (loebPreMeasure U_w M hUw) },
          (H ⟨⋃ k, (B k).1, MeasureTheory.NullMeasurableSet.iUnion fun k ↦ (B k).2⟩).1 =
            ⋃ k, (H (B k)).1) ∧
        (∀ (X : ℕ → Set ℕ) (hX : ∀ᶠ i in (U_w : Filter ℕ), X i ∈ M.algebra i),
          (H ⟨loebCyl U_w M X,
            (measurableSet_of_mem_loebAlgebra (loebCyl_mem_loebAlgebra hX)).nullMeasurableSet⟩).1 =
            loebCyl U_z (M.comap h) (X ∘ h)) := by
  classical
  obtain ⟨U_w, J₀, U_z, f_b, hUw, hUz, hmap, hfb_inj⟩ := exists_large_ultrafilter_split
  let M := diracProbMeasureOnNat
  refine ⟨M, U_w, hUw, ℕ × J₀, U_z, hUz, Prod.fst, hmap, diracProbMeasureOnNat_univ U_w, ?_⟩
  rintro ⟨H, Hcompl, HiUnion, Hcyl⟩
  let B_w := { B : Set (loebCarrier U_w M) //
    MeasureTheory.NullMeasurableSet B (loebPreMeasure U_w M hUw) }
  let huniv : ∀ X : ℕ → Set ℕ, ∀ᶠ i in (U_w : Filter ℕ), X i ∈ M.algebra i :=
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _
  let mkCyl : (ℕ → Set ℕ) → B_w := fun X ↦ ⟨loebCyl U_w M X,
    (measurableSet_of_mem_loebAlgebra (loebCyl_mem_loebAlgebra (huniv X))).nullMeasurableSet⟩
  let N₀ : Set (loebCarrier U_w M) := loebCyl U_w M (fun _ ↦ { n : ℕ | 1 ≤ n })
  have hN₀_null : loebPreMeasure U_w M hUw N₀ = 0 := by
    rw [loebPreMeasure_apply_eq hUw (loebCyl_mem_loebAlgebra (huniv _)),
      loebAddContent_loebCyl (huniv _),
      show ((fun n ↦ M.μ n { k : ℕ | 1 ≤ k }) : Filter.Germ (U_w : Filter ℕ) ℝ≥0∞) =
        ((0 : ℝ≥0∞) : Filter.Germ (U_w : Filter ℕ) ℝ≥0∞) from Filter.Germ.coe_eq.mpr
          (Filter.Eventually.of_forall fun _ ↦ by simp [M, diracProbMeasureOnNat])]
    exact U_w.st_const (0 : ℝ≥0∞)
  have hsub_null : ∀ {Z : Set (loebCarrier U_w M)}, Z ⊆ N₀ →
      MeasureTheory.NullMeasurableSet Z (loebPreMeasure U_w M hUw) := fun hZ ↦
    MeasureTheory.NullMeasurableSet.of_null (measure_mono_null hZ hN₀_null)
  let N₀_z := loebCyl U_z (M.comap Prod.fst) (fun _ ↦ { n : ℕ | 1 ≤ n })
  have hHN₀ : (H (mkCyl (fun _ ↦ { n : ℕ | 1 ≤ n }))).1 = N₀_z := Hcyl _ (huniv _)
  let ι : loebCarrier U_w M → (ℕ → ℕ) := fun y ↦ (exists_rep_loebCarrier y).choose
  have hι_inj : Function.Injective ι := fun y₁ y₂ hEq ↦ loebCarrier.ext <|
    (exists_rep_loebCarrier y₁).choose_spec.symm.trans
      ((congrArg (fun f : ℕ → ℕ ↦ (f : Filter.Germ (U_w : Filter ℕ) ℕ)) hEq).trans
        (exists_rep_loebCarrier y₂).choose_spec)
  have hx_ex : ∃ x ∈ N₀_z, x ∉ Set.range (pullbackCarrier (M := M) hmap.symm) := by
    by_contra hnot; push Not at hnot
    exact not_lt_of_ge ((Cardinal.mk_le_of_injective (f := fun b : Set (ℕ → Set ℕ) ↦
        (⟨loebCarrier.mk ((fun p : ℕ × J₀ ↦ 1 + f_b b p.2) :
              Filter.Germ (U_z : Filter (ℕ × J₀)) ℕ)
            (Filter.Eventually.of_forall (f := (U_z : Filter (ℕ × J₀))) fun _ ↦ Set.mem_univ _),
          mem_loebCyl_mk_iff.mpr (Filter.Eventually.of_forall fun _ ↦ Nat.le_add_right 1 _)⟩ :
          { x : loebCarrier U_z (M.comap Prod.fst) // x ∈ N₀_z }))
      fun b₁ b₂ hEq ↦ hfb_inj b₁ b₂ <| (Filter.Germ.coe_eq.mp (congrArg (fun (x :
        { y : loebCarrier U_z (M.comap Prod.fst) // y ∈ N₀_z }) ↦ loebCarrier.val x.1) hEq)).mono
        fun _ h ↦ by dsimp only at h; omega).trans
      ((Cardinal.mk_le_of_injective (f := fun x : { x : loebCarrier U_z (M.comap Prod.fst) //
          x ∈ N₀_z } ↦ (hnot x.1 x.2).choose) fun x₁ x₂ hEq ↦ Subtype.ext <|
        (hnot x₁.1 x₁.2).choose_spec.symm.trans (congrArg (pullbackCarrier hmap.symm) hEq |>.trans
          (hnot x₂.1 x₂.2).choose_spec)).trans
        ((Cardinal.mk_le_of_injective hι_inj).trans (Cardinal.mk_le_of_injective (f :=
          fun (g : ℕ → ℕ) n ↦ ({g n} : Set ℕ)) fun _ _ hEq ↦ funext fun n ↦
          Set.singleton_eq_singleton_iff.mp (congrFun hEq n)))))
      (by simpa [Cardinal.mk_set] using Cardinal.cantor (Cardinal.mk (ℕ → Set ℕ)))
  obtain ⟨x, hxN₀, hx_not_range⟩ := hx_ex
  let P : ℕ → ℕ → Set (loebCarrier U_w M) := fun n k ↦ { y ∈ N₀ | ι y n = k }
  have hP : ∀ n k, MeasureTheory.NullMeasurableSet (P n k) (loebPreMeasure U_w M hUw) :=
    fun n k ↦ hsub_null fun _ hy ↦ hy.1
  have hk_ex : ∀ n : ℕ, ∃ k : ℕ, x ∈ (H ⟨P n k, hP n k⟩).1 := fun n ↦ Set.mem_iUnion.mp <| by
    rw [← HiUnion fun k ↦ ⟨P n k, hP n k⟩, ← show mkCyl (fun _ ↦ { n : ℕ | 1 ≤ n }) =
        ⟨⋃ k, P n k, MeasureTheory.NullMeasurableSet.iUnion fun k ↦ hP n k⟩ from
      Subtype.ext (by ext y; simp [P, mkCyl, N₀]), hHN₀]
    exact hxN₀
  choose k hk using hk_ex
  let K : Set (loebCarrier U_w M) := ⋂ n : ℕ, P n (k n)
  have hK : MeasureTheory.NullMeasurableSet K (loebPreMeasure U_w M hUw) :=
    hsub_null (Set.iInter_subset_of_subset 0 fun _ hy ↦ hy.1)
  have hxK : x ∈ (H ⟨K, hK⟩).1 := by
    let U' : B_w := ⟨⋃ n, (P n (k n))ᶜ,
      MeasureTheory.NullMeasurableSet.iUnion fun n ↦ (hP n (k n)).compl⟩
    rw [show (⟨K, hK⟩ : B_w) = ⟨U'.1ᶜ, U'.2.compl⟩ from Subtype.ext (by ext y; simp [K, U']),
      Hcompl U', Set.mem_compl_iff, HiUnion fun n ↦ ⟨(P n (k n))ᶜ, (hP n (k n)).compl⟩,
      Set.mem_iUnion]
    rintro ⟨n, hn⟩; rw [Hcompl ⟨P n (k n), hP n (k n)⟩] at hn; exact hn (hk n)
  rcases K.eq_empty_or_nonempty with hK_empty | ⟨y₀, hy₀⟩
  · rw [show (⟨K, hK⟩ : B_w) = mkCyl (fun _ ↦ ∅) from
        Subtype.ext (hK_empty.trans (loebCyl_empty U_w M).symm), Hcyl _ (huniv _)] at hxK
    change x ∈ loebCyl U_z (M.comap Prod.fst) (fun _ ↦ ∅) at hxK
    rw [loebCyl_empty] at hxK; exact hxK.elim
  · have hy₀_cyl : K = loebCyl U_w M (fun i ↦ {ι y₀ i}) := by
      rw [Set.eq_singleton_iff_unique_mem.mpr ⟨hy₀, fun y hy ↦ hι_inj <| funext fun n ↦
        (Set.mem_iInter.mp hy n).2.trans (Set.mem_iInter.mp hy₀ n).2.symm⟩]
      ext y; induction y using loebCarrier.inductionOn with
      | h f _ =>
        rw [Set.mem_singleton_iff, mem_loebCyl_mk_iff, loebCarrier.ext_iff]
        change (f : Filter.Germ (U_w : Filter ℕ) ℕ) = loebCarrier.val y₀ ↔ _
        rw [← (exists_rep_loebCarrier y₀).choose_spec, Filter.Germ.coe_eq]
        exact Filter.eventually_congr
          (Filter.Eventually.of_forall fun _ ↦ Set.mem_singleton_iff.symm)
    rw [show (⟨K, hK⟩ : B_w) = mkCyl (fun i ↦ {ι y₀ i}) from Subtype.ext hy₀_cyl,
      Hcyl _ (huniv _)] at hxK
    induction x using loebCarrier.inductionOn with
    | h gₓ _ =>
      refine hx_not_range ⟨y₀, loebCarrier.ext ?_⟩
      change _ = (gₓ : Filter.Germ (U_z : Filter (ℕ × J₀)) ℕ)
      rw [show y₀ = loebCarrier.mk ((ι y₀ : Filter.Germ (U_w : Filter ℕ) ℕ))
          (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) from
          loebCarrier.ext (exists_rep_loebCarrier y₀).choose_spec.symm,
        pullbackCarrier_mk hmap.symm (ι y₀), Filter.Germ.coe_eq]
      exact (mem_loebCyl_mk_iff.mp hxK).mono fun _ h ↦ (Set.mem_singleton_iff.mp h).symm

/-- The canonical Boolean-algebra embedding `loebAlgebra U_w M → loebAlgebra U_z (M.comap h)`
sending `[X]_w ↦ [X ∘ h]_z`. -/
noncomputable def loebAlgebraEmbed (hw : U_w = U_z.map h) (A : loebAlgebra U_w M) :
    loebAlgebra U_z (M.comap h) := by
  classical
  let hA := mem_loebAlgebra_iff.mp A.2
  exact ⟨loebCyl U_z (M.comap h) (hA.choose ∘ h),
    loebCyl_mem_loebAlgebra (eventually_comp_of_map hw hA.choose_spec.1)⟩

/-- `loebAlgebraEmbed` sends `[X]_w` to `[X ∘ h]_z`. -/
theorem loebAlgebraEmbed_loebCyl (hw : U_w = U_z.map h) {X : I → Set O}
    (hX : ∀ᶠ i in (U_w : Filter I), X i ∈ M.algebra i) :
    (loebAlgebraEmbed hw ⟨loebCyl U_w M X, loebCyl_mem_loebAlgebra hX⟩).1 =
      loebCyl U_z (M.comap h) (X ∘ h) := by
  classical
  let hA := mem_loebAlgebra_iff.mp (loebCyl_mem_loebAlgebra (U := U_w) (M := M) hX)
  exact loebCyl_congr (eventually_comp_of_map hw
    ((loebCyl_eq_iff (hA.choose_spec.1.mono fun i hi ↦ M.subset_Ω i _ hi)
      (hX.mono fun i hi ↦ M.subset_Ω i _ hi)).mp hA.choose_spec.2.symm))

/-- `loebAlgebraEmbed` is injective. -/
theorem loebAlgebraEmbed_injective (hw : U_w = U_z.map h) :
    Function.Injective (loebAlgebraEmbed (M := M) hw) := by
  rintro ⟨_, X₁, hX₁, rfl⟩ ⟨_, X₂, hX₂, rfl⟩ hEq
  have hCyl : loebCyl U_z (M.comap h) (X₁ ∘ h) = loebCyl U_z (M.comap h) (X₂ ∘ h) := by
    have hval := congrArg Subtype.val hEq
    rwa [loebAlgebraEmbed_loebCyl hw hX₁, loebAlgebraEmbed_loebCyl hw hX₂] at hval
  exact Subtype.ext (loebCyl_congr (eventually_of_comp_map hw ((loebCyl_eq_iff
    ((eventually_comp_of_map hw hX₁).mono fun _ hj ↦ M.subset_Ω _ _ hj)
    ((eventually_comp_of_map hw hX₂).mono fun _ hj ↦ M.subset_Ω _ _ hj)).mp hCyl)))

/-- `loebAlgebraEmbed` preserves `∅`. -/
@[simp]
theorem loebAlgebraEmbed_empty (hw : U_w = U_z.map h) :
    (loebAlgebraEmbed hw ⟨∅, (isSetAlgebra_loebAlgebra U_w M).empty_mem⟩).1 = ∅ := by
  have hX : ∀ᶠ i in (U_w : Filter I), (∅ : Set O) ∈ M.algebra i :=
    Filter.Eventually.of_forall M.empty_mem
  rw [show (⟨∅, _⟩ : loebAlgebra U_w M) = ⟨loebCyl U_w M (fun _ ↦ ∅),
      loebCyl_mem_loebAlgebra hX⟩ from Subtype.ext (loebCyl_empty U_w M).symm,
    loebAlgebraEmbed_loebCyl hw hX]; exact loebCyl_empty U_z (M.comap h)

/-- `loebAlgebraEmbed` preserves `Set.univ`. -/
@[simp]
theorem loebAlgebraEmbed_univ (hw : U_w = U_z.map h) :
    (loebAlgebraEmbed hw ⟨Set.univ, (isSetAlgebra_loebAlgebra U_w M).univ_mem⟩).1 = Set.univ := by
  have hX : ∀ᶠ i in (U_w : Filter I), M.Ω i ∈ M.algebra i := Filter.Eventually.of_forall M.Ω_mem
  rw [show (⟨Set.univ, _⟩ : loebAlgebra U_w M) = ⟨loebCyl U_w M M.Ω,
      loebCyl_mem_loebAlgebra hX⟩ from Subtype.ext (loebCyl_univ U_w M).symm,
    loebAlgebraEmbed_loebCyl hw hX]; exact loebCyl_univ U_z (M.comap h)

/-- `loebAlgebraEmbed` preserves complements. -/
theorem loebAlgebraEmbed_compl (hw : U_w = U_z.map h) (A : loebAlgebra U_w M) :
    (loebAlgebraEmbed hw ⟨A.1ᶜ, (isSetAlgebra_loebAlgebra U_w M).compl_mem A.2⟩).1 =
      (loebAlgebraEmbed hw A).1ᶜ := by
  rcases A with ⟨_, X, hX, rfl⟩
  have hXc := hX.mono fun i hi ↦ M.sdiff_mem i _ hi
  rw [show (⟨(loebCyl U_w M X)ᶜ, _⟩ : loebAlgebra U_w M) =
      ⟨loebCyl U_w M (fun i ↦ M.Ω i \ X i), loebCyl_mem_loebAlgebra hXc⟩ from
      Subtype.ext (loebCyl_sdiff U_w M X).symm,
    loebAlgebraEmbed_loebCyl hw hXc, loebAlgebraEmbed_loebCyl hw hX]
  exact loebCyl_sdiff U_z (M.comap h) (X ∘ h)

/-- `loebAlgebraEmbed` preserves binary intersections. -/
theorem loebAlgebraEmbed_inter (hw : U_w = U_z.map h) (A B : loebAlgebra U_w M) :
    (loebAlgebraEmbed hw ⟨A.1 ∩ B.1, (isSetAlgebra_loebAlgebra U_w M).inter_mem A.2 B.2⟩).1 =
      (loebAlgebraEmbed hw A).1 ∩ (loebAlgebraEmbed hw B).1 := by
  rcases A with ⟨_, X₁, hX₁, rfl⟩; rcases B with ⟨_, X₂, hX₂, rfl⟩
  have hX₁₂ := (hX₁.and hX₂).mono fun i ⟨h1, h2⟩ ↦ M.inter_mem i _ h1 _ h2
  rw [show (⟨loebCyl U_w M X₁ ∩ loebCyl U_w M X₂, _⟩ : loebAlgebra U_w M) =
      ⟨loebCyl U_w M (fun i ↦ X₁ i ∩ X₂ i), loebCyl_mem_loebAlgebra hX₁₂⟩ from
      Subtype.ext (loebCyl_inter U_w M X₁ X₂).symm,
    loebAlgebraEmbed_loebCyl hw hX₁₂, loebAlgebraEmbed_loebCyl hw hX₁,
    loebAlgebraEmbed_loebCyl hw hX₂]; exact loebCyl_inter U_z (M.comap h) (X₁ ∘ h) (X₂ ∘ h)

/-- `loebAlgebraEmbed` preserves binary unions. -/
theorem loebAlgebraEmbed_union (hw : U_w = U_z.map h) (A B : loebAlgebra U_w M) :
    (loebAlgebraEmbed hw ⟨A.1 ∪ B.1, (isSetAlgebra_loebAlgebra U_w M).union_mem A.2 B.2⟩).1 =
      (loebAlgebraEmbed hw A).1 ∪ (loebAlgebraEmbed hw B).1 := by
  rcases A with ⟨_, X₁, hX₁, rfl⟩; rcases B with ⟨_, X₂, hX₂, rfl⟩
  have hX₁₂ := (hX₁.and hX₂).mono fun _ ⟨h1, h2⟩ ↦ M.union_mem h1 h2
  rw [show (⟨loebCyl U_w M X₁ ∪ loebCyl U_w M X₂, _⟩ : loebAlgebra U_w M) =
      ⟨loebCyl U_w M (fun i ↦ X₁ i ∪ X₂ i), loebCyl_mem_loebAlgebra hX₁₂⟩ from
      Subtype.ext (loebCyl_union U_w M X₁ X₂).symm,
    loebAlgebraEmbed_loebCyl hw hX₁₂, loebAlgebraEmbed_loebCyl hw hX₁,
    loebAlgebraEmbed_loebCyl hw hX₂]; exact loebCyl_union U_z (M.comap h) (X₁ ∘ h) (X₂ ∘ h)

/-- `loebAlgebraEmbed` preserves `loebAddContent`. -/
theorem loebAddContent_loebAlgebraEmbed (hw : U_w = U_z.map h) (A : loebAlgebra U_w M) :
    loebAddContent U_z (M.comap h) (loebAlgebraEmbed hw A).1 = loebAddContent U_w M A.1 := by
  rcases A with ⟨_, X, hX, rfl⟩
  rw [loebAlgebraEmbed_loebCyl hw hX, loebAddContent_loebCyl (eventually_comp_of_map hw hX),
    loebAddContent_loebCyl hX]
  let c := U_w.st ((fun i ↦ M.μ i (X i)) : Filter.Germ (U_w : Filter I) ℝ≥0∞)
  have htend_w : Filter.Tendsto (fun i ↦ M.μ i (X i)) (U_w : Filter I) (𝓝 c) :=
    (U_w.coe_mem_monadSet_iff_tendsto_nhds _).mp
      (U_w.st_mem_monadSet (mem_nearstandard_ennreal U_w _))
  have htend_z : Filter.Tendsto (fun j ↦ (M.comap h).μ j ((X ∘ h) j)) (U_z : Filter J) (𝓝 c) := by
    change Filter.Tendsto ((fun i ↦ M.μ i (X i)) ∘ h) (U_z : Filter J) (𝓝 c)
    rw [← Filter.tendsto_map'_iff]
    exact show Filter.Tendsto (fun i ↦ M.μ i (X i)) ((U_z.map h : Ultrafilter I) : Filter I) (𝓝 c)
      from hw ▸ htend_w
  exact U_z.st_of_mem_monadSet ((U_z.coe_mem_monadSet_iff_tendsto_nhds _).mpr htend_z)

/-- Truth-table map `loebCarrier U M → (ℕ → Bool)` recording membership in the cylinders
`loebCyl U M (X k)`. -/
noncomputable def truthTable (U : Ultrafilter I) (M : InternalFinAddMeasure O I)
    (X : ℕ → I → Set O) (x : loebCarrier U M) (k : ℕ) : Bool := by
  classical exact decide (x ∈ loebCyl U M (X k))

/-- Characterization of `truthTable U M X x k = true`. -/
@[simp]
theorem truthTable_eq_true_iff (U : Ultrafilter I) (M : InternalFinAddMeasure O I)
    (X : ℕ → I → Set O) (x : loebCarrier U M) (k : ℕ) :
    truthTable U M X x k = true ↔ x ∈ loebCyl U M (X k) := by
  classical
  exact (@decide_eq_true_eq (x ∈ loebCyl U M (X k)) (Classical.propDecidable _)).to_iff

/-- `truthTable U M X` is measurable for `loebSigmaAlgebra U M` whenever each `X k` is eventually
in `M.algebra`. -/
theorem truthTable_measurable {U : Ultrafilter I} {M : InternalFinAddMeasure O I}
    {X : ℕ → I → Set O} (hX : ∀ k, ∀ᶠ i in (U : Filter I), X k i ∈ M.algebra i) :
    @Measurable (loebCarrier U M) (ℕ → Bool) (loebSigmaAlgebra U M) inferInstance
      (truthTable U M X) := by
  let := loebSigmaAlgebra U M
  refine measurable_pi_iff.mpr fun k ↦ measurable_to_countable' fun b ↦ ?_
  cases b
  · rw [show (fun x ↦ truthTable U M X x k) ⁻¹' {false} = (loebCyl U M (X k))ᶜ by
      ext x; simp [truthTable]]
    exact (measurableSet_of_mem_loebAlgebra (loebCyl_mem_loebAlgebra (hX k))).compl
  · rw [show (fun x ↦ truthTable U M X x k) ⁻¹' {true} = loebCyl U M (X k) by
      ext x; simp [truthTable]]
    exact measurableSet_of_mem_loebAlgebra (loebCyl_mem_loebAlgebra (hX k))

/-- **Range invariance of truth-table maps**: for any countable sequence `X` in `M.algebra`,
`truthTable U_w M X` and `truthTable U_z (M.comap h) (fun k ↦ X k ∘ h)` have the exact same
range when `U_w = U_z.map h` and `U_w` is countably incomplete. -/
theorem range_truthTable_eq (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete) (X : ℕ → I → Set O) :
    Set.range (truthTable U_w M X) =
      Set.range (truthTable U_z (M.comap h) (fun k ↦ X k ∘ h)) := by
  classical
  ext b; constructor
  · rintro ⟨x, rfl⟩
    exact ⟨pullbackCarrier hw x, funext fun k ↦ Bool.eq_iff_iff.mpr
      (by simpa only [truthTable_eq_true_iff] using pullbackCarrier_mem_loebCyl_iff hw x (X k))⟩
  · rintro ⟨y, rfl⟩
    induction y using loebCarrier.inductionOn with
    | h g hg =>
      let yg := loebCarrier.mk (g : Filter.Germ (U_z : Filter J) O) hg
      have hE : ∀ k : ℕ, ∀ᶠ i in (U_w : Filter I), ∃ o ∈ M.Ω i, ∀ n ≤ k,
          (truthTable U_z (M.comap h) (fun m ↦ X m ∘ h) yg n = true ↔ o ∈ X n i) := fun k ↦ by
        have hstep : ∀ n ≤ k, ∀ᶠ j in (U_z : Filter J),
            (truthTable U_z (M.comap h) (fun m ↦ X m ∘ h) yg n = true ↔ g j ∈ X n (h j)) :=
          fun n _ ↦ by
            rw [truthTable_eq_true_iff, mem_loebCyl_mk_iff]
            by_cases hmem : ∀ᶠ j in (U_z : Filter J), g j ∈ X n (h j)
            · exact hmem.mono fun j hj ↦ by simp [hmem, hj]
            · exact (Ultrafilter.eventually_not.mpr hmem).mono fun j hj ↦ by simp [hmem, hj]
        have hall := (Filter.eventually_all_finset (Finset.range (k + 1))).mpr fun n hn ↦
          hstep n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
        exact eventually_of_comp_map hw ((hg.and hall).mono fun j ⟨hjΩ, hjall⟩ ↦
          ⟨g j, hjΩ, fun n hn ↦ hjall n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))⟩)
      obtain ⟨_, o₀, _⟩ := Filter.nonempty_of_mem (hE 0)
      have : Nonempty O := ⟨o₀⟩
      let R : ℕ → I → Set O := fun n i ↦ { o : O | o ∈ M.Ω i ∧
        (truthTable U_z (M.comap h) (fun m ↦ X m ∘ h) yg n = true ↔ o ∈ X n i) }
      obtain ⟨f, hf⟩ := Ultrafilter.IsCountablyIncomplete.exists_forall_eventually_mem hUw R
        fun k ↦ (hE k).mono fun _ ⟨o, hoΩ, ho⟩ ↦ ⟨o, fun n hn ↦ ⟨hoΩ, ho n hn⟩⟩
      refine ⟨loebCarrier.mk (f : Filter.Germ (U_w : Filter I) O) ((hf 0).mono fun _ h ↦ h.1),
        funext fun n ↦ Bool.eq_iff_iff.mpr ?_⟩
      rw [truthTable_eq_true_iff, mem_loebCyl_mk_iff, truthTable_eq_true_iff]
      have hfn := (hf n).mono fun _ hi ↦ hi.2
      by_cases hb : truthTable U_z (M.comap h) (fun m ↦ X m ∘ h) yg n = true
      · exact ⟨fun _ ↦ (truthTable_eq_true_iff _ _ _ _ _).mp hb,
          fun _ ↦ hfn.mono fun _ hi ↦ hi.mp hb⟩
      · exact ⟨fun hft ↦ False.elim (Ultrafilter.empty_notMem ((hft.and hfn).mono fun _ ⟨h1, h2⟩ ↦
          hb (h2.mpr h1))), fun hbt ↦ False.elim (hb ((truthTable_eq_true_iff _ _ _ _ _).mpr hbt))⟩

private def IsTruthTableMeasurable (U_w : Ultrafilter I) (M : InternalFinAddMeasure O I)
    (B : Set (loebCarrier U_w M)) : Prop :=
  ∃ (X : ℕ → I → Set O) (_ : ∀ k, ∀ᶠ i in (U_w : Filter I), X k i ∈ M.algebra i)
    (E : Set (ℕ → Bool)), MeasurableSet E ∧ B = truthTable U_w M X ⁻¹' E

private lemma isTruthTableMeasurable_of_measurableSet (U_w : Ultrafilter I)
    (M : InternalFinAddMeasure O I) {B : Set (loebCarrier U_w M)}
    (hB : MeasurableSet[loebSigmaAlgebra U_w M] B) : IsTruthTableMeasurable U_w M B := by
  let := loebSigmaAlgebra U_w M
  refine MeasurableSpace.generateFrom_induction (loebAlgebra U_w M)
    (fun S _ ↦ IsTruthTableMeasurable U_w M S) ?_ ?_ ?_ ?_ B hB
  · rintro _ ⟨X₀, hX₀, rfl⟩ _
    exact ⟨fun _ ↦ X₀, fun _ ↦ hX₀, (fun b : ℕ → Bool ↦ b 0) ⁻¹' {true},
      (measurable_pi_apply 0) (MeasurableSet.singleton true),
      by ext x; simp [truthTable_eq_true_iff]⟩
  · exact ⟨fun _ _ ↦ ∅, fun _ ↦ Filter.Eventually.of_forall M.empty_mem, ∅,
      MeasurableSet.empty, by simp⟩
  · rintro S _ ⟨X, hX, E, hEm, rfl⟩; exact ⟨X, hX, Eᶜ, hEm.compl, rfl⟩
  · intro S _ ih
    choose X hX E hEm hEq using ih
    let Y : ℕ → I → Set O := fun n ↦ X (Nat.unpair n).1 (Nat.unpair n).2
    let proj : ℕ → (ℕ → Bool) → (ℕ → Bool) := fun m b k ↦ b (Nat.pair m k)
    have hproj : ∀ m x, proj m (truthTable U_w M Y x) = truthTable U_w M (X m) x :=
      fun m x ↦ by ext k; simp [proj, truthTable, Y, Nat.unpair_pair]
    refine ⟨Y, fun n ↦ hX (Nat.unpair n).1 (Nat.unpair n).2, ⋃ m, proj m ⁻¹' E m,
      MeasurableSet.iUnion fun m ↦ (hEm m).preimage
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (Nat.pair m k)), ?_⟩
    ext x; simp only [Set.mem_iUnion, Set.mem_preimage, hproj]
    exact exists_congr fun m ↦ Set.ext_iff.mp (hEq m) x

private lemma preimage_truthTable_eq_iff (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete)
    {X₁ X₂ : ℕ → I → Set O} (E₁ E₂ : Set (ℕ → Bool)) :
    truthTable U_w M X₁ ⁻¹' E₁ = truthTable U_w M X₂ ⁻¹' E₂ ↔
      truthTable U_z (M.comap h) (fun k ↦ X₁ k ∘ h) ⁻¹' E₁ =
        truthTable U_z (M.comap h) (fun k ↦ X₂ k ∘ h) ⁻¹' E₂ := by
  let X₃ : ℕ → I → Set O := fun n ↦ if Even n then X₁ (n / 2) else X₂ (n / 2)
  let p₁ : (ℕ → Bool) → (ℕ → Bool) := fun b k ↦ b (2 * k)
  let p₂ : (ℕ → Bool) → (ℕ → Bool) := fun b k ↦ b (2 * k + 1)
  have hdiv : ∀ k : ℕ, (2 * k + 1) / 2 = k := fun k ↦ by omega
  have hp₁_w : ∀ x, p₁ (truthTable U_w M X₃ x) = truthTable U_w M X₁ x := fun x ↦ by
    ext k; simp [p₁, truthTable, X₃]
  have hp₂_w : ∀ x, p₂ (truthTable U_w M X₃ x) = truthTable U_w M X₂ x := fun x ↦ by
    ext k; simp [p₂, truthTable, X₃, Nat.not_even_iff_odd.mpr ⟨k, rfl⟩, hdiv k]
  have hp₁_z : ∀ y, p₁ (truthTable U_z (M.comap h) (fun k ↦ X₃ k ∘ h) y) =
      truthTable U_z (M.comap h) (fun k ↦ X₁ k ∘ h) y := fun y ↦ by ext k; simp [p₁, truthTable, X₃]
  have hp₂_z : ∀ y, p₂ (truthTable U_z (M.comap h) (fun k ↦ X₃ k ∘ h) y) =
      truthTable U_z (M.comap h) (fun k ↦ X₂ k ∘ h) y := fun y ↦ by
    ext k; simp [p₂, truthTable, X₃, Nat.not_even_iff_odd.mpr ⟨k, rfl⟩, hdiv k]
  have hrange := range_truthTable_eq (M := M) hw hUw X₃
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩ <;> ext z
  · obtain ⟨x, hx⟩ : truthTable U_z (M.comap h) (fun k ↦ X₃ k ∘ h) z ∈
        Set.range (truthTable U_w M X₃) := hrange ▸ ⟨z, rfl⟩
    simpa [Set.mem_preimage, ← hp₁_z z, ← hp₂_z z, ← hx, hp₁_w x, hp₂_w x] using
      Set.ext_iff.mp hEq x
  · obtain ⟨y, hy⟩ : truthTable U_w M X₃ z ∈
        Set.range (truthTable U_z (M.comap h) (fun k ↦ X₃ k ∘ h)) := hrange ▸ ⟨z, rfl⟩
    simpa [Set.mem_preimage, ← hp₁_w z, ← hp₂_w z, ← hy, hp₁_z y, hp₂_z y] using
      Set.ext_iff.mp hEq y

/-- The canonical injective $\sigma$-algebra homomorphism from `loebSigmaAlgebra U_w M` into
`loebSigmaAlgebra U_z (M.comap h)` induced by `h : J → I` with `U_w = U_z.map h` and countably
incomplete `U_w`. -/
noncomputable def loebSigmaAlgebraEmbed (hw : U_w = U_z.map h)
    (B : { S : Set (loebCarrier U_w M) // MeasurableSet[loebSigmaAlgebra U_w M] S }) :
    { S : Set (loebCarrier U_z (M.comap h)) //
      MeasurableSet[loebSigmaAlgebra U_z (M.comap h)] S } :=
  let hrep := isTruthTableMeasurable_of_measurableSet U_w M B.2
  ⟨truthTable U_z (M.comap h) (fun k ↦ hrep.choose k ∘ h) ⁻¹' hrep.choose_spec.choose_spec.choose,
    hrep.choose_spec.choose_spec.choose_spec.1.preimage
      (truthTable_measurable fun k ↦ eventually_comp_of_map hw (hrep.choose_spec.choose k))⟩

private lemma loebSigmaAlgebraEmbed_eq_of_rep (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete)
    {B : Set (loebCarrier U_w M)} (hB : MeasurableSet[loebSigmaAlgebra U_w M] B)
    {X : ℕ → I → Set O} {E : Set (ℕ → Bool)} (hEq : B = truthTable U_w M X ⁻¹' E) :
    (loebSigmaAlgebraEmbed hw ⟨B, hB⟩).1 = truthTable U_z (M.comap h) (fun k ↦ X k ∘ h) ⁻¹' E :=
  (preimage_truthTable_eq_iff (M := M) hw hUw _ _).mp
    ((isTruthTableMeasurable_of_measurableSet U_w M
      hB).choose_spec.choose_spec.choose_spec.2.symm.trans hEq)

/-- `loebSigmaAlgebraEmbed` is injective. -/
theorem loebSigmaAlgebraEmbed_injective (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete) :
    Function.Injective (loebSigmaAlgebraEmbed (M := M) hw) := by
  rintro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ hEq
  obtain ⟨X₁, _, E₁, _, hrep₁⟩ := isTruthTableMeasurable_of_measurableSet U_w M hB₁
  obtain ⟨X₂, _, E₂, _, hrep₂⟩ := isTruthTableMeasurable_of_measurableSet U_w M hB₂
  have hval := congrArg Subtype.val hEq
  rw [loebSigmaAlgebraEmbed_eq_of_rep hw hUw hB₁ hrep₁,
    loebSigmaAlgebraEmbed_eq_of_rep hw hUw hB₂ hrep₂] at hval
  exact Subtype.ext (hrep₁.trans (((preimage_truthTable_eq_iff (M := M) hw hUw E₁ E₂).mpr
    hval).trans hrep₂.symm))

/-- `loebSigmaAlgebraEmbed` preserves `∅`. -/
theorem loebSigmaAlgebraEmbed_empty (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete) :
    (loebSigmaAlgebraEmbed (M := M) hw ⟨∅, MeasurableSet.empty⟩).1 = ∅ :=
  loebSigmaAlgebraEmbed_eq_of_rep (M := M) hw hUw MeasurableSet.empty
    (X := fun _ _ ↦ ∅) (E := ∅) rfl

/-- `loebSigmaAlgebraEmbed` preserves `Set.univ`. -/
theorem loebSigmaAlgebraEmbed_univ (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete) :
    (loebSigmaAlgebraEmbed (M := M) hw ⟨Set.univ, MeasurableSet.univ⟩).1 = Set.univ :=
  loebSigmaAlgebraEmbed_eq_of_rep (M := M) hw hUw MeasurableSet.univ
    (X := fun _ _ ↦ ∅) (E := Set.univ) rfl

/-- `loebSigmaAlgebraEmbed` preserves complements. -/
theorem loebSigmaAlgebraEmbed_compl (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete)
    (B : { S : Set (loebCarrier U_w M) // MeasurableSet[loebSigmaAlgebra U_w M] S }) :
    (loebSigmaAlgebraEmbed hw ⟨B.1ᶜ, B.2.compl⟩).1 = (loebSigmaAlgebraEmbed hw B).1ᶜ := by
  obtain ⟨X, _, E, _, hrep⟩ := isTruthTableMeasurable_of_measurableSet U_w M B.2
  rw [loebSigmaAlgebraEmbed_eq_of_rep hw hUw B.2.compl (show B.1ᶜ = truthTable U_w M X ⁻¹' Eᶜ by
      rw [hrep]; rfl), loebSigmaAlgebraEmbed_eq_of_rep hw hUw B.2 hrep]; rfl

/-- `loebSigmaAlgebraEmbed` preserves countable unions. -/
theorem loebSigmaAlgebraEmbed_iUnion (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete)
    (B : ℕ → { S : Set (loebCarrier U_w M) // MeasurableSet[loebSigmaAlgebra U_w M] S }) :
    (loebSigmaAlgebraEmbed hw ⟨⋃ m, (B m).1, MeasurableSet.iUnion fun m ↦ (B m).2⟩).1 =
      ⋃ m, (loebSigmaAlgebraEmbed hw (B m)).1 := by
  choose X E hEq using fun m ↦ show ∃ (X : ℕ → I → Set O) (E : Set (ℕ → Bool)),
      (B m).1 = truthTable U_w M X ⁻¹' E from
    let ⟨X, _, E, _, h⟩ := isTruthTableMeasurable_of_measurableSet U_w M (B m).2; ⟨X, E, h⟩
  let Y : ℕ → I → Set O := fun n ↦ X (Nat.unpair n).1 (Nat.unpair n).2
  let proj : ℕ → (ℕ → Bool) → (ℕ → Bool) := fun m b k ↦ b (Nat.pair m k)
  have hproj_w : ∀ m x, proj m (truthTable U_w M Y x) = truthTable U_w M (X m) x :=
    fun m x ↦ by ext k; simp [proj, truthTable, Y, Nat.unpair_pair]
  have hproj_z : ∀ m y, proj m (truthTable U_z (M.comap h) (fun k ↦ Y k ∘ h) y) =
      truthTable U_z (M.comap h) (fun k ↦ X m k ∘ h) y :=
    fun m y ↦ by ext k; simp [proj, truthTable, Y, Nat.unpair_pair]
  have hUnionEq : (⋃ m, (B m).1) = truthTable U_w M Y ⁻¹' (⋃ m, proj m ⁻¹' E m) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_preimage, hproj_w]
    exact exists_congr fun m ↦ Set.ext_iff.mp (hEq m) x
  rw [loebSigmaAlgebraEmbed_eq_of_rep hw hUw (MeasurableSet.iUnion fun m ↦ (B m).2) hUnionEq]
  ext y; simp only [Set.mem_preimage, Set.mem_iUnion,
    loebSigmaAlgebraEmbed_eq_of_rep hw hUw (B _).2 (hEq _), hproj_z]

/-- `loebSigmaAlgebraEmbed` preserves binary intersections. -/
theorem loebSigmaAlgebraEmbed_inter (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete)
    (B₁ B₂ : { S : Set (loebCarrier U_w M) // MeasurableSet[loebSigmaAlgebra U_w M] S }) :
    (loebSigmaAlgebraEmbed hw ⟨B₁.1 ∩ B₂.1, B₁.2.inter B₂.2⟩).1 =
      (loebSigmaAlgebraEmbed hw B₁).1 ∩ (loebSigmaAlgebraEmbed hw B₂).1 := by
  let Bseq : ℕ → { S : Set (loebCarrier U_w M) // MeasurableSet[loebSigmaAlgebra U_w M] S } :=
    fun n ↦ if n = 0 then ⟨B₁.1ᶜ, B₁.2.compl⟩ else ⟨B₂.1ᶜ, B₂.2.compl⟩
  have hUnion : (⋃ n, (Bseq n).1) = (B₁.1 ∩ B₂.1)ᶜ := by
    ext x; simp only [Bseq, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_inter_iff, not_and]
    exact ⟨fun ⟨n, hn⟩ h1 h2 ↦ by rcases eq_or_ne n 0 with rfl | _ <;> simp_all, fun hn ↦
      (Classical.em (x ∈ B₁.1)).elim (fun h1 ↦ ⟨1, by simp [hn h1]⟩) fun h1 ↦ ⟨0, by simp [h1]⟩⟩
  let U : { S : Set (loebCarrier U_w M) // MeasurableSet[loebSigmaAlgebra U_w M] S } :=
    ⟨⋃ n, (Bseq n).1, MeasurableSet.iUnion fun n ↦ (Bseq n).2⟩
  rw [show (⟨B₁.1 ∩ B₂.1, B₁.2.inter B₂.2⟩ :
      { S : Set (loebCarrier U_w M) // MeasurableSet[loebSigmaAlgebra U_w M] S }) =
      ⟨U.1ᶜ, U.2.compl⟩ from Subtype.ext (by simp [U, hUnion]),
    loebSigmaAlgebraEmbed_compl hw hUw U, loebSigmaAlgebraEmbed_iUnion hw hUw Bseq]
  have hc₁ := loebSigmaAlgebraEmbed_compl hw hUw B₁
  have hc₂ := loebSigmaAlgebraEmbed_compl hw hUw B₂
  ext y; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff]
  exact ⟨fun hnot ↦ ⟨by simpa [Bseq, hc₁] using fun h' ↦ hnot ⟨0, h'⟩,
      by simpa [Bseq, hc₂] using fun h' ↦ hnot ⟨1, h'⟩⟩,
    fun ⟨_, _⟩ ⟨n, hn⟩ ↦ by rcases eq_or_ne n 0 with rfl | _ <;> simp_all [Bseq]⟩

/-- `loebSigmaAlgebraEmbed` agrees with `loebAlgebraEmbed` on `loebAlgebra U_w M`, sending
`[X]_w ↦ [X ∘ h]_z`. -/
theorem loebSigmaAlgebraEmbed_loebCyl (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete) {X : I → Set O}
    (hX : ∀ᶠ i in (U_w : Filter I), X i ∈ M.algebra i) :
    (loebSigmaAlgebraEmbed hw ⟨loebCyl U_w M X,
      measurableSet_of_mem_loebAlgebra (loebCyl_mem_loebAlgebra hX)⟩).1 =
      loebCyl U_z (M.comap h) (X ∘ h) := by
  have hrep : loebCyl U_w M X = truthTable U_w M (fun _ ↦ X) ⁻¹' {b : ℕ → Bool | b 0 = true} := by
    ext x; simp [truthTable_eq_true_iff]
  rw [loebSigmaAlgebraEmbed_eq_of_rep hw hUw
    (measurableSet_of_mem_loebAlgebra (loebCyl_mem_loebAlgebra hX)) hrep]
  ext y; simp [truthTable_eq_true_iff]

private noncomputable def pushforwardLoebMeasure (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete) (hUz : (U_z : Filter J).IsCountablyIncomplete) :
    @MeasureTheory.Measure (loebCarrier U_w M) (loebSigmaAlgebra U_w M) :=
  Measure.ofMeasurable
    (fun S hS ↦ loebPreMeasure U_z (M.comap h) hUz (loebSigmaAlgebraEmbed hw ⟨S, hS⟩).1)
    (by change loebPreMeasure U_z (M.comap h) hUz
          (loebSigmaAlgebraEmbed hw ⟨∅, MeasurableSet.empty⟩).1 = 0
        rw [loebSigmaAlgebraEmbed_empty hw hUw, measure_empty])
    (fun f hf hdisj ↦ by
      rw [loebSigmaAlgebraEmbed_iUnion hw hUw (fun k ↦ ⟨f k, hf k⟩)]
      exact @MeasureTheory.measure_iUnion _ _ (loebSigmaAlgebra U_z (M.comap h))
        (loebPreMeasure U_z (M.comap h) hUz) _ _ (fun i j hij ↦ by
          dsimp only [Function.onFun]
          rw [Set.disjoint_iff_inter_eq_empty,
            ← loebSigmaAlgebraEmbed_inter hw hUw ⟨f i, hf i⟩ ⟨f j, hf j⟩,
            show (⟨f i ∩ f j, (hf i).inter (hf j)⟩ :
              { S : Set (loebCarrier U_w M) // MeasurableSet S }) = ⟨∅, MeasurableSet.empty⟩ from
              Subtype.ext (Set.disjoint_iff_inter_eq_empty.mp (hdisj hij)),
            loebSigmaAlgebraEmbed_empty hw hUw])
        fun k ↦ (loebSigmaAlgebraEmbed hw ⟨f k, hf k⟩).2)

/-- When `loebPreMeasure U_w M hU_w` is $\sigma$-finite, `loebSigmaAlgebraEmbed` preserves the
Carathéodory measure $\overline{m}$. -/
theorem loebPreMeasure_loebSigmaAlgebraEmbed_eq (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete) (hUz : (U_z : Filter J).IsCountablyIncomplete)
    [SigmaFinite (loebPreMeasure U_w M hUw)]
    (B : { S : Set (loebCarrier U_w M) // MeasurableSet[loebSigmaAlgebra U_w M] S }) :
    loebPreMeasure U_z (M.comap h) hUz (loebSigmaAlgebraEmbed hw B).1 =
      loebPreMeasure U_w M hUw B.1 := by
  let m := loebSigmaAlgebra U_w M
  let ν : @Measure (loebCarrier U_w M) m := pushforwardLoebMeasure hw hUw hUz
  have hν_eq : ν = loebPreMeasure U_w M hUw := by
    let S := @MeasureTheory.spanningSets _ m (loebPreMeasure U_w M hUw)
    have hcov : ∀ n : ℕ, ∃ f : ℕ → Set (loebCarrier U_w M), (∀ k, f k ∈ loebAlgebra U_w M) ∧
        S n ⊆ ⋃ k, f k ∧ loebPreMeasure U_w M hUw (⋃ k, f k) < ⊤ := fun n ↦ by
      have hfin :=
        (@MeasureTheory.measure_spanningSets_lt_top _ m (loebPreMeasure U_w M hUw) _ n).ne
      obtain ⟨f, hfmem, hfsub, hflt⟩ :=
        exists_iUnion_loebAlgebra_superset_lt hUw (S n) hfin one_ne_zero
      exact ⟨f, hfmem, hfsub, hflt.trans_le (le_of_lt (ENNReal.add_lt_top.mpr
        ⟨lt_top_iff_ne_top.mpr hfin, ENNReal.one_lt_top⟩))⟩
    choose f hfmem hfsub hflt using hcov
    let C : ℕ → Set (loebCarrier U_w M) := fun k ↦ f (Nat.unpair k).1 (Nat.unpair k).2
    refine (@Measure.ext_of_generateFrom_of_iUnion _ m (loebPreMeasure U_w M hUw) ν
      (loebAlgebra U_w M) C rfl (isPiSystem_loebAlgebra U_w M) ?_ (fun k ↦ hfmem _ _) ?_ ?_).symm
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp
        ((@MeasureTheory.iUnion_spanningSets _ m (loebPreMeasure U_w M hUw) _) ▸ Set.mem_univ x)
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hfsub n hxn)
      exact ⟨Nat.pair n k, by simpa [C, Nat.unpair_pair] using hxk⟩
    · exact fun k ↦ ((measure_mono (μ := loebPreMeasure U_w M hUw)
        (Set.subset_iUnion (f (Nat.unpair k).1) (Nat.unpair k).2)).trans_lt
          (hflt (Nat.unpair k).1)).ne
    · rintro A ⟨X, hX, rfl⟩
      rw [loebPreMeasure_apply_eq hUw (loebCyl_mem_loebAlgebra hX)]
      change loebAddContent U_w M (loebCyl U_w M X) = ν (loebCyl U_w M X)
      dsimp only [ν, pushforwardLoebMeasure]
      rw [@Measure.ofMeasurable_apply _ m _ _ _ _
          (measurableSet_of_mem_loebAlgebra (loebCyl_mem_loebAlgebra hX)),
        loebSigmaAlgebraEmbed_loebCyl hw hUw hX,
        loebPreMeasure_apply_eq hUz (loebCyl_mem_loebAlgebra (eventually_comp_of_map hw hX))]
      have hEmb := loebAddContent_loebAlgebraEmbed (M := M) hw
        ⟨loebCyl U_w M X, loebCyl_mem_loebAlgebra hX⟩
      rw [loebAlgebraEmbed_loebCyl hw hX] at hEmb; exact hEmb.symm
  have hval := congrArg (fun μ ↦ μ B.1) hν_eq
  dsimp only [ν, pushforwardLoebMeasure] at hval
  rwa [@Measure.ofMeasurable_apply _ m _ _ _ _ B.2] at hval

/-- **Sharp Repaired Proposition 4.12 (`main.tex:1080–1110`)**: given `h : J → I` with
`U_w = U_z.map h` and countably incomplete `U_w`, there exists an injective $\sigma$-algebra
homomorphism `H` from `loebSigmaAlgebra U_w M` into `loebSigmaAlgebra U_z (M.comap h)` preserving
`∅`, `Set.univ`, complements, and countable unions, restricting to `[X]_w ↦ [X ∘ h]_z` on
`loebAlgebra U_w M`, and preserving the Carathéodory measure whenever `loebPreMeasure U_w M hUw`
is $\sigma$-finite. -/
theorem loebSigmaAlgebraEmbedding (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete) :
    ∃ H : { S : Set (loebCarrier U_w M) // MeasurableSet[loebSigmaAlgebra U_w M] S } →
      { S : Set (loebCarrier U_z (M.comap h)) //
        MeasurableSet[loebSigmaAlgebra U_z (M.comap h)] S },
      Function.Injective H ∧
      (H ⟨∅, MeasurableSet.empty⟩).1 = ∅ ∧
      (H ⟨Set.univ, MeasurableSet.univ⟩).1 = Set.univ ∧
      (∀ B, (H ⟨B.1ᶜ, B.2.compl⟩).1 = (H B).1ᶜ) ∧
      (∀ B : ℕ → { S : Set (loebCarrier U_w M) // MeasurableSet[loebSigmaAlgebra U_w M] S },
        (H ⟨⋃ k, (B k).1, MeasurableSet.iUnion fun k ↦ (B k).2⟩).1 = ⋃ k, (H (B k)).1) ∧
      (∀ (X : I → Set O) (hX : ∀ᶠ i in (U_w : Filter I), X i ∈ M.algebra i),
        (H ⟨loebCyl U_w M X, measurableSet_of_mem_loebAlgebra (loebCyl_mem_loebAlgebra hX)⟩).1 =
          loebCyl U_z (M.comap h) (X ∘ h)) ∧
      (∀ [SigmaFinite (loebPreMeasure U_w M hUw)]
        (hUz : (U_z : Filter J).IsCountablyIncomplete) B,
        loebPreMeasure U_z (M.comap h) hUz (H B).1 = loebPreMeasure U_w M hUw B.1) :=
  ⟨loebSigmaAlgebraEmbed hw, loebSigmaAlgebraEmbed_injective hw hUw,
    loebSigmaAlgebraEmbed_empty hw hUw, loebSigmaAlgebraEmbed_univ hw hUw,
    loebSigmaAlgebraEmbed_compl hw hUw, loebSigmaAlgebraEmbed_iUnion hw hUw,
    fun _ hX ↦ loebSigmaAlgebraEmbed_loebCyl hw hUw hX,
    fun hUz B ↦ loebPreMeasure_loebSigmaAlgebraEmbed_eq hw hUw hUz B⟩

/-- Equivalence modulo `loebPreMeasure`-null sets on `NullMeasurableSet` subsets of
`loebCarrier U M`. -/
def loebMeasureAlgebraSetoid (U : Ultrafilter I) (M : InternalFinAddMeasure O I)
    (hU : (U : Filter I).IsCountablyIncomplete) :
    Setoid { B : Set (loebCarrier U M) //
      MeasureTheory.NullMeasurableSet B (loebPreMeasure U M hU) } where
  r B₁ B₂ := B₁.1 =ᵐ[loebPreMeasure U M hU] B₂.1
  iseqv := ⟨fun _ ↦ by rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The completion-level Loeb measure algebra $\widehat{\mathcal{B}} / \mathcal{N}$ of
null-measurable sets modulo `loebPreMeasure`-null sets. -/
abbrev LoebMeasureAlgebra (U : Ultrafilter I) (M : InternalFinAddMeasure O I)
    (hU : (U : Filter I).IsCountablyIncomplete) :=
  Quotient (loebMeasureAlgebraSetoid U M hU)

private lemma loebSigmaAlgebraEmbed_ae_eq_iff (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete) (hUz : (U_z : Filter J).IsCountablyIncomplete)
    [SigmaFinite (loebPreMeasure U_w M hUw)]
    {T₁ T₂ : Set (loebCarrier U_w M)} (hT₁ : MeasurableSet[loebSigmaAlgebra U_w M] T₁)
    (hT₂ : MeasurableSet[loebSigmaAlgebra U_w M] T₂) :
    (loebSigmaAlgebraEmbed hw ⟨T₁, hT₁⟩).1 =ᵐ[loebPreMeasure U_z (M.comap h) hUz]
      (loebSigmaAlgebraEmbed hw ⟨T₂, hT₂⟩).1 ↔ T₁ =ᵐ[loebPreMeasure U_w M hUw] T₂ := by
  have hdiff : ∀ {A B : Set (loebCarrier U_w M)} (hA : MeasurableSet[loebSigmaAlgebra U_w M] A)
      (hB : MeasurableSet[loebSigmaAlgebra U_w M] B),
      (loebSigmaAlgebraEmbed hw ⟨A \ B, hA.diff hB⟩).1 =
        (loebSigmaAlgebraEmbed hw ⟨A, hA⟩).1 \ (loebSigmaAlgebraEmbed hw ⟨B, hB⟩).1 :=
    fun {A B} hA hB ↦ by
      rw [show (⟨A \ B, hA.diff hB⟩ :
          { S : Set (loebCarrier U_w M) // MeasurableSet[loebSigmaAlgebra U_w M] S }) =
          ⟨A ∩ Bᶜ, hA.inter hB.compl⟩ from Subtype.ext rfl,
        loebSigmaAlgebraEmbed_inter hw hUw ⟨A, hA⟩ ⟨Bᶜ, hB.compl⟩,
        loebSigmaAlgebraEmbed_compl hw hUw ⟨B, hB⟩]; rfl
  rw [MeasureTheory.ae_eq_set, MeasureTheory.ae_eq_set, ← hdiff hT₁ hT₂, ← hdiff hT₂ hT₁,
    loebPreMeasure_loebSigmaAlgebraEmbed_eq hw hUw hUz ⟨T₁ \ T₂, hT₁.diff hT₂⟩,
    loebPreMeasure_loebSigmaAlgebraEmbed_eq hw hUw hUz ⟨T₂ \ T₁, hT₂.diff hT₁⟩]

/-- Canonical measure-algebra embedding
`LoebMeasureAlgebra U_w M hUw → LoebMeasureAlgebra U_z (M.comap h) hUz` induced by `U_w = U_z.map h`
when `loebPreMeasure U_w M hUw` is $\sigma$-finite. -/
noncomputable def loebMeasureAlgebraEmbed (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete) (hUz : (U_z : Filter J).IsCountablyIncomplete)
    [SigmaFinite (loebPreMeasure U_w M hUw)] :
    LoebMeasureAlgebra U_w M hUw → LoebMeasureAlgebra U_z (M.comap h) hUz :=
  Quotient.lift
    (fun B ↦
      let hT := B.2.exists_measurable_subset_ae_eq
      let E := loebSigmaAlgebraEmbed hw ⟨hT.choose, hT.choose_spec.2.1⟩
      ⟦⟨E.1, E.2.nullMeasurableSet⟩⟧)
    fun B₁ B₂ hB ↦ Quotient.sound <| (loebSigmaAlgebraEmbed_ae_eq_iff hw hUw hUz
      B₁.2.exists_measurable_subset_ae_eq.choose_spec.2.1
      B₂.2.exists_measurable_subset_ae_eq.choose_spec.2.1).mpr
      (B₁.2.exists_measurable_subset_ae_eq.choose_spec.2.2.trans
        (hB.trans B₂.2.exists_measurable_subset_ae_eq.choose_spec.2.2.symm))

private lemma loebMeasureAlgebraEmbed_eq_iff (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete) (hUz : (U_z : Filter J).IsCountablyIncomplete)
    [SigmaFinite (loebPreMeasure U_w M hUw)]
    (B : { S : Set (loebCarrier U_w M) //
      MeasureTheory.NullMeasurableSet S (loebPreMeasure U_w M hUw) })
    {T : Set (loebCarrier U_w M)} (hTm : MeasurableSet[loebSigmaAlgebra U_w M] T)
    (hTae : T =ᵐ[loebPreMeasure U_w M hUw] B.1)
    (B' : { S : Set (loebCarrier U_z (M.comap h)) //
      MeasureTheory.NullMeasurableSet S (loebPreMeasure U_z (M.comap h) hUz) }) :
    loebMeasureAlgebraEmbed hw hUw hUz ⟦B⟧ = ⟦B'⟧ ↔
      (loebSigmaAlgebraEmbed hw ⟨T, hTm⟩).1 =ᵐ[loebPreMeasure U_z (M.comap h) hUz] B'.1 := by
  rw [show (⟦B⟧ : LoebMeasureAlgebra U_w M hUw) = ⟦⟨T, hTm.nullMeasurableSet⟩⟧ from
      Quotient.sound hTae.symm,
    show loebMeasureAlgebraEmbed hw hUw hUz ⟦⟨T, hTm.nullMeasurableSet⟩⟧ =
      ⟦⟨(loebSigmaAlgebraEmbed hw ⟨T, hTm⟩).1,
        (loebSigmaAlgebraEmbed hw ⟨T, hTm⟩).2.nullMeasurableSet⟩⟧ from
      Quotient.sound <| (loebSigmaAlgebraEmbed_ae_eq_iff hw hUw hUz
        hTm.nullMeasurableSet.exists_measurable_subset_ae_eq.choose_spec.2.1 hTm).mpr
        hTm.nullMeasurableSet.exists_measurable_subset_ae_eq.choose_spec.2.2]
  exact Quotient.eq

/-- **Completion-Level Measure-Algebra Embedding**: under `U_w = U_z.map h` and
`SigmaFinite (loebPreMeasure U_w M hUw)`, `loebMeasureAlgebraEmbed` is an injective Boolean
$\sigma$-homomorphism `LoebMeasureAlgebra U_w M hUw → LoebMeasureAlgebra U_z (M.comap h) hUz`
preserving `∅`, `Set.univ`, complements, countable unions, cylinder classes `[X]_w ↦ [X ∘ h]_z`,
and `loebMeasure`. -/
theorem loebMeasureAlgebraEmbedding (hw : U_w = U_z.map h)
    (hUw : (U_w : Filter I).IsCountablyIncomplete) (hUz : (U_z : Filter J).IsCountablyIncomplete)
    [SigmaFinite (loebPreMeasure U_w M hUw)] :
    ∃ H : LoebMeasureAlgebra U_w M hUw → LoebMeasureAlgebra U_z (M.comap h) hUz,
      Function.Injective H ∧
      H ⟦⟨∅, MeasurableSet.empty.nullMeasurableSet⟩⟧ =
        ⟦⟨∅, MeasurableSet.empty.nullMeasurableSet⟩⟧ ∧
      H ⟦⟨Set.univ, MeasurableSet.univ.nullMeasurableSet⟩⟧ =
        ⟦⟨Set.univ, MeasurableSet.univ.nullMeasurableSet⟩⟧ ∧
      (∀ B B', H ⟦B⟧ = ⟦B'⟧ → H ⟦⟨B.1ᶜ, B.2.compl⟩⟧ = ⟦⟨B'.1ᶜ, B'.2.compl⟩⟧) ∧
      (∀ (B : ℕ → { S : Set (loebCarrier U_w M) //
          MeasureTheory.NullMeasurableSet S (loebPreMeasure U_w M hUw) })
        (B' : ℕ → { S : Set (loebCarrier U_z (M.comap h)) //
          MeasureTheory.NullMeasurableSet S (loebPreMeasure U_z (M.comap h) hUz) }),
        (∀ k, H ⟦B k⟧ = ⟦B' k⟧) →
        H ⟦⟨⋃ k, (B k).1, MeasureTheory.NullMeasurableSet.iUnion fun k ↦ (B k).2⟩⟧ =
          ⟦⟨⋃ k, (B' k).1, MeasureTheory.NullMeasurableSet.iUnion fun k ↦ (B' k).2⟩⟧) ∧
      (∀ (X : I → Set O) (hX : ∀ᶠ i in (U_w : Filter I), X i ∈ M.algebra i),
        H ⟦⟨loebCyl U_w M X, (measurableSet_of_mem_loebAlgebra
            (loebCyl_mem_loebAlgebra hX)).nullMeasurableSet⟩⟧ =
          ⟦⟨loebCyl U_z (M.comap h) (X ∘ h), (measurableSet_of_mem_loebAlgebra
            (loebCyl_mem_loebAlgebra (Filter.Eventually.mono
              (Ultrafilter.mem_map.mp (hw ▸ hX :
                ∀ᶠ i in ((U_z.map h : Ultrafilter I) : Filter I), X i ∈ M.algebra i))
              fun j hj ↦ by
                rw [InternalFinAddMeasure.comap_algebra]; exact hj))).nullMeasurableSet⟩⟧) ∧
      (∀ B B', H ⟦B⟧ = ⟦B'⟧ →
        loebMeasure U_z (M.comap h) hUz B'.1 = loebMeasure U_w M hUw B.1) := by
  refine ⟨loebMeasureAlgebraEmbed hw hUw hUz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q₁ q₂ hEq
    induction q₁ using Quotient.inductionOn with
    | h B₁ => induction q₂ using Quotient.inductionOn with
      | h B₂ =>
        refine Quotient.sound ?_
        have hae := (loebSigmaAlgebraEmbed_ae_eq_iff hw hUw hUz
          B₁.2.exists_measurable_subset_ae_eq.choose_spec.2.1
          B₂.2.exists_measurable_subset_ae_eq.choose_spec.2.1).mp (Quotient.exact hEq)
        exact B₁.2.exists_measurable_subset_ae_eq.choose_spec.2.2.symm.trans
          (hae.trans B₂.2.exists_measurable_subset_ae_eq.choose_spec.2.2)
  · exact (loebMeasureAlgebraEmbed_eq_iff hw hUw hUz ⟨∅, MeasurableSet.empty.nullMeasurableSet⟩
      MeasurableSet.empty (by rfl) ⟨∅, MeasurableSet.empty.nullMeasurableSet⟩).mpr
      (by rw [loebSigmaAlgebraEmbed_empty hw hUw])
  · exact (loebMeasureAlgebraEmbed_eq_iff hw hUw hUz
      ⟨Set.univ, MeasurableSet.univ.nullMeasurableSet⟩ MeasurableSet.univ (by rfl)
      ⟨Set.univ, MeasurableSet.univ.nullMeasurableSet⟩).mpr
      (by rw [loebSigmaAlgebraEmbed_univ hw hUw])
  · intro B B' hEq
    obtain ⟨T, _, hTm, hTae⟩ := B.2.exists_measurable_subset_ae_eq
    refine (loebMeasureAlgebraEmbed_eq_iff hw hUw hUz ⟨B.1ᶜ, B.2.compl⟩ hTm.compl
      (Filter.EventuallyEqSet.compl hTae) ⟨B'.1ᶜ, B'.2.compl⟩).mpr ?_
    rw [loebSigmaAlgebraEmbed_compl hw hUw ⟨T, hTm⟩]
    exact Filter.EventuallyEqSet.compl
      ((loebMeasureAlgebraEmbed_eq_iff hw hUw hUz B hTm hTae B').mp hEq)
  · intro B B' hEq
    choose T _ hTm hTae using fun k ↦ (B k).2.exists_measurable_subset_ae_eq
    have hUnion_ae : (⋃ k, T k) =ᵐ[loebPreMeasure U_w M hUw] ⋃ k, (B k).1 := by
      filter_upwards [MeasureTheory.ae_all_iff.mpr hTae] with x hx
      exact Set.mem_iUnion.trans ((exists_congr hx).trans Set.mem_iUnion.symm)
    have hEae : ∀ k, (loebSigmaAlgebraEmbed hw ⟨T k, hTm k⟩).1
        =ᵐ[loebPreMeasure U_z (M.comap h) hUz] (B' k).1 :=
      fun k ↦ (loebMeasureAlgebraEmbed_eq_iff hw hUw hUz (B k) (hTm k) (hTae k) (B' k)).mp (hEq k)
    refine (loebMeasureAlgebraEmbed_eq_iff hw hUw hUz
      ⟨⋃ k, (B k).1, MeasureTheory.NullMeasurableSet.iUnion fun k ↦ (B k).2⟩
      (MeasurableSet.iUnion hTm) hUnion_ae
      ⟨⋃ k, (B' k).1, MeasureTheory.NullMeasurableSet.iUnion fun k ↦ (B' k).2⟩).mpr ?_
    rw [loebSigmaAlgebraEmbed_iUnion hw hUw (fun k ↦ ⟨T k, hTm k⟩)]
    filter_upwards [MeasureTheory.ae_all_iff.mpr hEae] with y hy
    exact Set.mem_iUnion.trans ((exists_congr hy).trans Set.mem_iUnion.symm)
  · intro X hX
    exact (loebMeasureAlgebraEmbed_eq_iff hw hUw hUz ⟨loebCyl U_w M X,
        (measurableSet_of_mem_loebAlgebra (loebCyl_mem_loebAlgebra hX)).nullMeasurableSet⟩
      (measurableSet_of_mem_loebAlgebra (loebCyl_mem_loebAlgebra hX)) (by rfl)
      ⟨loebCyl U_z (M.comap h) (X ∘ h), (measurableSet_of_mem_loebAlgebra
        (loebCyl_mem_loebAlgebra (Filter.Eventually.mono (Ultrafilter.mem_map.mp (hw ▸ hX :
            ∀ᶠ i in ((U_z.map h : Ultrafilter I) : Filter I), X i ∈ M.algebra i))
          fun j hj ↦ by
            rw [InternalFinAddMeasure.comap_algebra]; exact hj))).nullMeasurableSet⟩).mpr
      (by rw [loebSigmaAlgebraEmbed_loebCyl hw hUw hX])
  · intro B B' hEq
    obtain ⟨T, _, hTm, hTae⟩ := B.2.exists_measurable_subset_ae_eq
    have hEae := (loebMeasureAlgebraEmbed_eq_iff hw hUw hUz B hTm hTae B').mp hEq
    rw [loebMeasure_apply, loebMeasure_apply, ← MeasureTheory.measure_congr hEae,
      loebPreMeasure_loebSigmaAlgebraEmbed_eq hw hUw hUz ⟨T, hTm⟩,
      MeasureTheory.measure_congr hTae]

end RepairedEmbedding

end PropositionEmbedding

end Papers.arxiv_2301_00367
