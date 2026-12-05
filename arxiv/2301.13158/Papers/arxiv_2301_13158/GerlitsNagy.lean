module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boaz Tsaban, "Selection principles and
   proofs from the Book", arXiv:2301.13158, https://arxiv.org/abs/2301.13158v1, DOI:
   https://doi.org/10.4153/S0008439523000905. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13158.PointFiniteCovers
public import Papers.arxiv_2301_13158.Quasinormal
public import PaperLib.Topology.Instances.CantorSpace
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Data.Nat.Pairing

/-!
# The Gerlits--Nagy Space $\mathrm{T}(X)$ and Theorem 2.5

Formalization of the Gerlits--Nagy space $\mathrm{T}(X)$ and Theorem 2.5 in Section 2 of Boaz
Tsaban, *"Selection principles and proofs from the Book"* (`arXiv:2301.13158`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `initialSegments`: set $A_x \subseteq \{0,1\}^*$ of finite initial segments of
  $x \in \{0,1\}^{\mathbb{N}}$.
- `GerlitsNagyBase`, `GerlitsNagySpace`: the locally compact base space $X \oplus \{0,1\}^*$ and
  its one-point compactification $\mathrm{T}(X)$.
- `tendsto_coe_inr_infty_iff`, `tendsto_coe_inr_infty_iff_pointFinite_of_injective`:
  characterization of sequences in $\{0,1\}^*$ converging to $\infty$ in $\mathrm{T}(X)$.
- `isAlphaOneSpace_gerlitsNagySpace_iff`: Theorem 2.5 characterizing when $\mathrm{T}(X)$ is an
  $\alpha_1$ space.
- `isAlphaOneSpace_gerlitsNagySpace_of_countable`, `isAlphaOneSpace_gerlitsNagySpace_range_lt`,
  `not_isAlphaOneSpace_gerlitsNagySpace_univ`: positive and negative witnesses.
-/

public section

namespace Papers.arxiv_2301_13158

open Filter Set
open scoped Topology

/-! ### Local combinatorial and measurability helpers -/

section Helpers

private lemma exists_forall_ge_notMem_of_finite {S : Set ℕ} (hS : S.Finite) :
    ∃ N : ℕ, ∀ m ≥ N, m ∉ S :=
  ⟨hS.toFinset.sup id + 1, fun _ hm hxm ↦
    Nat.not_succ_le_self _ ((Finset.le_sup (f := id) (hS.mem_toFinset.mpr hxm)).trans' hm)⟩

private noncomputable def enumCountableInfinite {α : Type*} {S : Set α}
    (hcnt : S.Countable) (hinf : S.Infinite) : ℕ ≃ S :=
  have : Countable S := hcnt.to_subtype
  have : Infinite S := hinf.to_subtype
  Classical.choice nonempty_equiv_of_countable

private lemma exists_enum_countable_infinite {α : Type*} {S : Set α}
    (hcnt : S.Countable) (hinf : S.Infinite) :
    ∃ f : ℕ → α, Function.Injective f ∧ range f = S := by
  let e := enumCountableInfinite hcnt hinf
  exact ⟨fun n ↦ (e n).1, Subtype.val_injective.comp e.injective,
    Set.ext fun x ↦ ⟨fun ⟨n, hn⟩ ↦ hn ▸ (e n).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩⟩

private lemma measurable_natSeq_of_measurableSet_le {X : Type*} [MeasurableSpace X]
    (g : X → ℕ → ℕ) (hle : ∀ n M : ℕ, MeasurableSet {x : X | g x n ≤ M}) :
    Measurable g :=
  Measurable.of_eval fun n ↦ measurable_to_countable fun x₀ ↦ by
    rcases hgx : g x₀ n with _ | M
    · simpa [show (fun x ↦ g x n) ⁻¹' {0} = {x : X | g x n ≤ 0} by ext; simp] using hle n 0
    · have heq : (fun x ↦ g x n) ⁻¹' {M + 1} =
          {x : X | g x n ≤ M + 1} \ {x : X | g x n ≤ M} := by
        ext x; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]; omega
      exact heq ▸ (hle n (M + 1)).diff (hle n M)

private lemma finite_sdiff_range_seqDirectSum_tail {Y : Type*} (s : ℕ → ℕ → Y) (k : ℕ → ℕ)
    (n : ℕ) : (range (s n) \ range (seqDirectSum fun i m ↦ s i (m + k i))).Finite := by
  refine ((finite_lt_nat (k n)).image (s n)).subset ?_
  rintro _ ⟨⟨m, rfl⟩, hnot⟩
  refine ⟨m, ?_, rfl⟩
  exact not_le.mp fun (hge : k n ≤ m) ↦
    hnot ⟨Nat.pair n (m - k n), by simp [Nat.sub_add_cancel hge]⟩

end Helpers

/-! ### The Gerlits--Nagy space $\mathrm{T}(X)$ and Theorem 2.5 -/

section GerlitsNagy

/-- The set $A_x \subseteq \{0,1\}^*$ of all finite initial segments of
$x \in \{0,1\}^{\mathbb{N}}$. -/
def initialSegments (x : ℕ → Bool) : Set (List Bool) := {w : List Bool | x ∈ PiNat.wordCylinder w}

theorem initialSegments_def (x : ℕ → Bool) :
    initialSegments x = {w : List Bool | x ∈ PiNat.wordCylinder w} := by rfl

@[simp, grind =]
theorem mem_initialSegments_iff {x : ℕ → Bool} {w : List Bool} :
    w ∈ initialSegments x ↔ x ∈ PiNat.wordCylinder w := by rfl

/-- The underlying locally compact space $X \oplus \{0,1\}^*$ of the Gerlits--Nagy space, where
points of $\{0,1\}^*$ are isolated and basic neighborhoods of $x \in X$ have the form
$\{x\} \cup (A_x \setminus F)$ for finite $F \subseteq \{0,1\}^*$. -/
@[ext] structure GerlitsNagyBase (X : Set (ℕ → Bool)) : Type where
  /-- Underlying point in $X \oplus \{0,1\}^*$. -/
  val : X ⊕ List Bool

/-- Embed a point $x \in X$ into `GerlitsNagyBase X`. -/
def GerlitsNagyBase.inl {X : Set (ℕ → Bool)} (x : X) : GerlitsNagyBase X := ⟨Sum.inl x⟩

/-- Embed a finite binary word $s \in \{0,1\}^*$ into `GerlitsNagyBase X`. -/
def GerlitsNagyBase.inr {X : Set (ℕ → Bool)} (s : List Bool) : GerlitsNagyBase X := ⟨Sum.inr s⟩

theorem GerlitsNagyBase.inl_def {X : Set (ℕ → Bool)} (x : X) :
    GerlitsNagyBase.inl x = ⟨Sum.inl x⟩ := by rfl

theorem GerlitsNagyBase.inr_def {X : Set (ℕ → Bool)} (s : List Bool) :
    (GerlitsNagyBase.inr s : GerlitsNagyBase X) = ⟨Sum.inr s⟩ := by rfl

@[simp]
theorem GerlitsNagyBase.val_inl {X : Set (ℕ → Bool)} (x : X) :
    (GerlitsNagyBase.inl x).val = Sum.inl x := by rfl

@[simp]
theorem GerlitsNagyBase.val_inr {X : Set (ℕ → Bool)} (s : List Bool) :
    (GerlitsNagyBase.inr s : GerlitsNagyBase X).val = Sum.inr s := by rfl

@[simp]
theorem GerlitsNagyBase.inl_inj {X : Set (ℕ → Bool)} {x y : X} :
    GerlitsNagyBase.inl x = GerlitsNagyBase.inl y ↔ x = y :=
  ⟨fun h ↦ Sum.inl.inj (congrArg GerlitsNagyBase.val h), congrArg GerlitsNagyBase.inl⟩

@[simp]
theorem GerlitsNagyBase.inr_inj {X : Set (ℕ → Bool)} {s t : List Bool} :
    (GerlitsNagyBase.inr s : GerlitsNagyBase X) = GerlitsNagyBase.inr t ↔ s = t :=
  ⟨fun h ↦ Sum.inr.inj (congrArg GerlitsNagyBase.val h), congrArg GerlitsNagyBase.inr⟩

@[simp]
theorem GerlitsNagyBase.inl_ne_inr {X : Set (ℕ → Bool)} (x : X) (s : List Bool) :
    GerlitsNagyBase.inl x ≠ GerlitsNagyBase.inr s :=
  fun h ↦ nomatch congrArg GerlitsNagyBase.val h

@[simp]
theorem GerlitsNagyBase.inr_ne_inl {X : Set (ℕ → Bool)} (s : List Bool) (x : X) :
    GerlitsNagyBase.inr s ≠ GerlitsNagyBase.inl x :=
  (GerlitsNagyBase.inl_ne_inr x s).symm

/-- Topology on `GerlitsNagyBase X` in which points of $\{0,1\}^*$ are isolated and basic
neighborhoods of $x \in X$ are $\{x\} \cup (A_x \setminus F)$ with $F$ finite. -/
instance instTopologicalSpaceGerlitsNagyBase (X : Set (ℕ → Bool)) :
    TopologicalSpace (GerlitsNagyBase X) where
  IsOpen U := ∀ x : X, GerlitsNagyBase.inl x ∈ U →
    ∃ F : Set (List Bool), F.Finite ∧ (GerlitsNagyBase.inr '' (initialSegments x.1 \ F)) ⊆ U
  isOpen_univ _ _ := ⟨∅, finite_empty, subset_univ _⟩
  isOpen_inter U V hU hV x hx := by
    obtain ⟨F₁, hF₁, hsub₁⟩ := hU x hx.1; obtain ⟨F₂, hF₂, hsub₂⟩ := hV x hx.2
    refine ⟨F₁ ∪ F₂, hF₁.union hF₂, ?_⟩
    rintro _ ⟨w, ⟨hwA, hwF⟩, rfl⟩
    exact ⟨hsub₁ ⟨w, ⟨hwA, fun h1 ↦ hwF (Or.inl h1)⟩, rfl⟩,
      hsub₂ ⟨w, ⟨hwA, fun h2 ↦ hwF (Or.inr h2)⟩, rfl⟩⟩
  isOpen_sUnion 𝒮 h𝒮 x hx := by
    obtain ⟨U, hU𝒮, hxU⟩ := mem_sUnion.mp hx; obtain ⟨F, hF, hsub⟩ := h𝒮 U hU𝒮 x hxU
    exact ⟨F, hF, hsub.trans (subset_sUnion_of_mem hU𝒮)⟩

theorem isOpen_gerlitsNagyBase_iff {X : Set (ℕ → Bool)} {U : Set (GerlitsNagyBase X)} :
    IsOpen U ↔ ∀ x : X, GerlitsNagyBase.inl x ∈ U →
      ∃ F : Set (List Bool), F.Finite ∧ (GerlitsNagyBase.inr '' (initialSegments x.1 \ F)) ⊆ U :=
  Iff.rfl

private def gerlitsNagyBasicNhds {X : Set (ℕ → Bool)} (x : X) (F : Set (List Bool)) :
    Set (GerlitsNagyBase X) :=
  {GerlitsNagyBase.inl x} ∪ GerlitsNagyBase.inr '' (initialSegments x.1 \ F)

private lemma isOpen_gerlitsNagyBasicNhds {X : Set (ℕ → Bool)} (x : X)
    {F : Set (List Bool)} (hF : F.Finite) : IsOpen (gerlitsNagyBasicNhds x F) := by
  rintro y (hy1 | ⟨w, _, hw⟩)
  · have hyx := GerlitsNagyBase.inl_inj.mp (mem_singleton_iff.mp hy1); subst hyx
    exact ⟨F, hF, subset_union_right⟩
  · exact absurd hw (GerlitsNagyBase.inr_ne_inl w y)

private lemma mem_nhds_gerlitsNagyBase_inl_iff {X : Set (ℕ → Bool)} {x : X}
    {U : Set (GerlitsNagyBase X)} :
    U ∈ nhds (GerlitsNagyBase.inl x) ↔
      ∃ F : Set (List Bool), F.Finite ∧ gerlitsNagyBasicNhds x F ⊆ U := by
  refine ⟨fun hU ↦ ?_, fun ⟨F, hF, hsub⟩ ↦
    Filter.mem_of_superset ((isOpen_gerlitsNagyBasicNhds x hF).mem_nhds (Or.inl rfl)) hsub⟩
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU; obtain ⟨F, hF, hFV⟩ := hVo x hxV
  refine ⟨F, hF, ?_⟩
  rintro _ (hz1 | hz2)
  · rw [mem_singleton_iff] at hz1; exact hVU (hz1 ▸ hxV)
  · exact hVU (hFV hz2)

private lemma finite_length_le_list_bool (L : ℕ) : {s : List Bool | s.length ≤ L}.Finite := by
  have heq : {s : List Bool | s.length ≤ L} = ⋃ l ≤ L, {s : List Bool | s.length = l} := by
    ext s; simp
  rw [heq]
  refine (finite_le_nat L).biUnion fun l _ ↦
    ((finite_univ : (univ : Set (Fin l → Bool)).Finite).image List.ofFn).subset fun s hs ↦ ?_
  dsimp only [mem_ofPred_eq] at hs; subst hs; exact ⟨fun i ↦ s[i.1], mem_univ _, List.ofFn_getElem⟩

private lemma isClosed_singleton_gnInr {X : Set (ℕ → Bool)} (s : List Bool) :
    IsClosed ({GerlitsNagyBase.inr s} : Set (GerlitsNagyBase X)) := by
  rw [← isOpen_compl_iff]; refine fun _ _ ↦ ⟨{s}, finite_singleton s, ?_⟩
  rintro _ ⟨w, ⟨_, hws⟩, rfl⟩ hEq; exact hws (GerlitsNagyBase.inr_inj.mp hEq)

private lemma isClosed_gerlitsNagyBasicNhds_empty {X : Set (ℕ → Bool)} (x : X) :
    IsClosed (gerlitsNagyBasicNhds x ∅) := by
  rw [← isOpen_compl_iff]; intro y hy
  have hxy_ne : x.1 ≠ y.1 := fun hEq ↦ hy (Or.inl (by rw [Subtype.ext hEq.symm, mem_singleton_iff]))
  obtain ⟨N, hN⟩ : ∃ n : ℕ, x.1 n ≠ y.1 n := by by_contra h; push Not at h; exact hxy_ne (funext h)
  refine ⟨initialSegments x.1 ∩ initialSegments y.1,
    (finite_length_le_list_bool N).subset fun s ⟨hsx, hsy⟩ ↦ not_lt.mp fun hgt ↦
      hN ((PiNat.mem_wordCylinder_iff.mp hsx N hgt).trans
        (PiNat.mem_wordCylinder_iff.mp hsy N hgt).symm), ?_⟩
  rintro _ ⟨w, ⟨hwy, hwnot⟩, rfl⟩ (h1 | ⟨w', ⟨hw'x, _⟩, hw'_eq⟩)
  · exact GerlitsNagyBase.inl_ne_inr x w (mem_singleton_iff.mp h1).symm
  · have hweq := GerlitsNagyBase.inr_inj.mp hw'_eq; subst hweq; exact hwnot ⟨hw'x, hwy⟩

private lemma isCompact_gerlitsNagyBasicNhds_empty {X : Set (ℕ → Bool)} (x : X) :
    IsCompact (gerlitsNagyBasicNhds x ∅) := by
  classical
  refine isCompact_iff_finite_subcover.mpr fun U hUo hUcov ↦ ?_
  obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hUcov (Or.inl rfl))
  obtain ⟨F, hF, hFsub⟩ := hUo i₀ x hxi₀
  have hFin_fin : (initialSegments x.1 ∩ F).Finite := hF.inter_of_right _
  choose idx hidx using fun w (hw : w ∈ initialSegments x.1 ∩ F) ↦
    mem_iUnion.mp (hUcov (Or.inr ⟨w, ⟨hw.1, notMem_empty _⟩, rfl⟩))
  refine ⟨insert i₀ (hFin_fin.toFinset.attach.image fun w ↦
    idx w.1 (hFin_fin.mem_toFinset.mp w.2)), fun z hz ↦ ?_⟩
  rcases hz with hz1 | ⟨w, ⟨hwx, _⟩, rfl⟩
  · rw [mem_singleton_iff.mp hz1]; exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hxi₀⟩
  · by_cases hwF : w ∈ F
    · exact mem_iUnion₂.mpr ⟨idx w ⟨hwx, hwF⟩, Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨⟨w, hFin_fin.mem_toFinset.mpr ⟨hwx, hwF⟩⟩, Finset.mem_attach _ _, rfl⟩), hidx w ⟨hwx, hwF⟩⟩
    · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hFsub ⟨w, ⟨hwx, hwF⟩, rfl⟩⟩

private lemma gerlitsNagyBase_compact_subcover {X : Set (ℕ → Bool)}
    {K : Set (GerlitsNagyBase X)} (hK : IsCompact K) :
    ∃ (Ix : Finset X) (Iw : Finset (List Bool)),
      K ⊆ (⋃ x ∈ Ix, gerlitsNagyBasicNhds x ∅) ∪ (⋃ w ∈ Iw, {GerlitsNagyBase.inr w}) := by
  classical
  let U : X ⊕ List Bool → Set (GerlitsNagyBase X)
    | Sum.inl x => gerlitsNagyBasicNhds x ∅
    | Sum.inr w => {GerlitsNagyBase.inr w}
  have hUo : ∀ i, IsOpen (U i)
    | Sum.inl x => isOpen_gerlitsNagyBasicNhds x finite_empty
    | Sum.inr w => fun x h ↦ absurd (mem_singleton_iff.mp h) (GerlitsNagyBase.inl_ne_inr x w)
  have hcov : K ⊆ ⋃ i, U i := by
    rintro ⟨i⟩ _; cases i with
    | inl x => exact mem_iUnion.mpr ⟨Sum.inl x, Or.inl rfl⟩
    | inr w => exact mem_iUnion.mpr ⟨Sum.inr w, mem_singleton_iff.mpr rfl⟩
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover U hUo hcov
  refine ⟨I.preimage Sum.inl Sum.inl_injective.injOn,
    I.preimage Sum.inr Sum.inr_injective.injOn, fun z hzK ↦ ?_⟩
  obtain ⟨i, hiI, hzi⟩ := mem_iUnion₂.mp (hI hzK)
  cases i with
  | inl x => exact Or.inl (mem_iUnion₂.mpr ⟨x, Finset.mem_preimage.mpr hiI, hzi⟩)
  | inr w => exact Or.inr (mem_iUnion₂.mpr ⟨w, Finset.mem_preimage.mpr hiI, hzi⟩)

/-- The Gerlits--Nagy space $\mathrm{T}(X)$, defined as the one-point compactification of
$X \oplus \{0,1\}^*$. -/
abbrev GerlitsNagySpace (X : Set (ℕ → Bool)) : Type := OnePoint (GerlitsNagyBase X)

/-- A sequence $(a_n)_{n \in \mathbb{N}}$ in $\{0,1\}^*$ converges to $\infty$ in $\mathrm{T}(X)$
if and only if every word $s \in \{0,1\}^*$ appears only finitely often in $(a_n)$ and the family
of basic clopen cylinders $\{[a_n] : n \in \mathbb{N}\}$ is point-finite on $X$. -/
theorem tendsto_coe_inr_infty_iff {X : Set (ℕ → Bool)} (a : ℕ → List Bool) :
    Filter.Tendsto
        (fun n ↦ ((GerlitsNagyBase.inr (a n) : GerlitsNagyBase X) : GerlitsNagySpace X))
        Filter.atTop (nhds OnePoint.infty) ↔
      (∀ s : List Bool, {n : ℕ | a n = s}.Finite) ∧
      ∀ x : X, {n : ℕ | x.1 ∈ PiNat.wordCylinder (a n)}.Finite := by
  rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
  refine ⟨fun h ↦ ⟨fun s ↦ ?_, fun x ↦ ?_⟩, fun ⟨hword, hcyl⟩ K ⟨_, hK_comp⟩ ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp
      (h {GerlitsNagyBase.inr s} ⟨isClosed_singleton_gnInr s, isCompact_singleton⟩)
    refine (finite_lt_nat N).subset fun n (hns : a n = s) ↦ ?_
    change n < N; by_contra hge; rw [not_lt] at hge
    rcases hN n hge with ⟨y, hy_not, hy_eq⟩ | hn2
    · exact hy_not ((OnePoint.coe_injective hy_eq : y = GerlitsNagyBase.inr (a n)) ▸
        mem_singleton_iff.mpr (congrArg GerlitsNagyBase.inr hns))
    · exact OnePoint.coe_ne_infty _ (mem_singleton_iff.mp hn2)
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h (gerlitsNagyBasicNhds x ∅)
      ⟨isClosed_gerlitsNagyBasicNhds_empty x, isCompact_gerlitsNagyBasicNhds_empty x⟩)
    refine (finite_lt_nat N).subset fun n (hxn : x.1 ∈ PiNat.wordCylinder (a n)) ↦ ?_
    change n < N; by_contra hge; rw [not_lt] at hge
    rcases hN n hge with ⟨y, hy_not, hy_eq⟩ | hn2
    · exact hy_not ((OnePoint.coe_injective hy_eq : y = GerlitsNagyBase.inr (a n)) ▸
        Or.inr ⟨a n, ⟨hxn, notMem_empty _⟩, rfl⟩)
    · exact OnePoint.coe_ne_infty _ (mem_singleton_iff.mp hn2)
  · obtain ⟨Ix, Iw, hK_sub⟩ := gerlitsNagyBase_compact_subcover hK_comp
    have hfin_K : {n : ℕ | GerlitsNagyBase.inr (a n) ∈ K}.Finite := by
      refine ((Ix.finite_toSet.biUnion fun x _ ↦ hcyl x).union
        (Iw.finite_toSet.biUnion fun w _ ↦ hword w)).subset fun n hn ↦ ?_
      rcases hK_sub hn with hx_un | hw_un
      · obtain ⟨x, hxI, h1 | ⟨w, ⟨hwx, _⟩, hw_eq⟩⟩ := mem_iUnion₂.mp hx_un
        · exact absurd (mem_singleton_iff.mp h1) (GerlitsNagyBase.inl_ne_inr x (a n)).symm
        · have hweq := GerlitsNagyBase.inr_inj.mp hw_eq; subst hweq
          exact Or.inl (mem_iUnion₂.mpr ⟨x, hxI, hwx⟩)
      · obtain ⟨w, hwI, hwn⟩ := mem_iUnion₂.mp hw_un
        exact Or.inr (mem_iUnion₂.mpr ⟨w, hwI,
          GerlitsNagyBase.inr_inj.mp (mem_singleton_iff.mp hwn)⟩)
    obtain ⟨N, hN⟩ := exists_forall_ge_notMem_of_finite hfin_K
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ Or.inl ⟨GerlitsNagyBase.inr (a n), hN n hn, rfl⟩⟩

/-- When $(a_n)_{n \in \mathbb{N}}$ is an injective sequence in $\{0,1\}^*$, convergence to
$\infty$ in $\mathrm{T}(X)$ holds if and only if the family $\{[a_n] : n \in \mathbb{N}\}$ is
point-finite on $X$. -/
theorem tendsto_coe_inr_infty_iff_pointFinite_of_injective {X : Set (ℕ → Bool)}
    {a : ℕ → List Bool} (ha : Function.Injective a) :
    Filter.Tendsto
        (fun n ↦ ((GerlitsNagyBase.inr (a n) : GerlitsNagyBase X) : GerlitsNagySpace X))
        Filter.atTop (nhds OnePoint.infty) ↔
      ∀ x : X, {n : ℕ | x.1 ∈ PiNat.wordCylinder (a n)}.Finite := by
  rw [tendsto_coe_inr_infty_iff]
  exact and_iff_right fun s ↦ (finite_singleton s).preimage ha.injOn

private lemma exists_seq_tendsto_infty_covering_inl (X : Set (ℕ → Bool))
    (s : ℕ → ℕ → GerlitsNagySpace X) :
    ∃ t₁ : ℕ → GerlitsNagySpace X, Tendsto t₁ atTop (nhds OnePoint.infty) ∧
      ((⋃ n, range (s n)) ∩ range fun x : X ↦ (GerlitsNagyBase.inl x : GerlitsNagySpace X)) ⊆
        range t₁ := by
  classical
  let S_inl : Set (GerlitsNagySpace X) := (⋃ n, range (s n)) ∩
    range fun x : X ↦ (GerlitsNagyBase.inl x : GerlitsNagySpace X)
  have hSinl_cnt : S_inl.Countable :=
    (countable_iUnion fun n ↦ countable_range (s n)).mono inter_subset_left
  rcases S_inl.finite_or_infinite with hfin | hinf
  · let F : Finset (GerlitsNagySpace X) := hfin.toFinset
    refine ⟨fun k ↦ if hk : k < F.card then (F.equivFin.symm ⟨k, hk⟩).1 else OnePoint.infty,
      tendsto_const_nhds.congr' (EventuallyEq.symm (eventually_atTop.mpr
        ⟨F.card, fun k hk ↦ by simp [not_lt.mpr hk]⟩)), fun z hz ↦
      ⟨(F.equivFin ⟨z, hfin.mem_toFinset.mpr hz⟩).1,
        by simp [(F.equivFin ⟨z, hfin.mem_toFinset.mpr hz⟩).2]⟩⟩
  · let e : ℕ ≃ S_inl := enumCountableInfinite hSinl_cnt hinf
    let t₁ : ℕ → GerlitsNagySpace X := fun k ↦ (e k).1
    have ht₁_inj : Function.Injective t₁ := Subtype.val_injective.comp e.injective
    refine ⟨t₁, OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr fun K ⟨_, hK_comp⟩ ↦ ?_,
      fun z hz ↦ ⟨e.symm ⟨z, hz⟩, by simp [t₁]⟩⟩
    obtain ⟨Ix, _, hK_sub⟩ := gerlitsNagyBase_compact_subcover hK_comp
    have hK_inl_fin : (K ∩ range GerlitsNagyBase.inl : Set (GerlitsNagyBase X)).Finite := by
      refine (Ix.finite_toSet.image GerlitsNagyBase.inl).subset fun _ ⟨hzK, ⟨x, hx_eq⟩⟩ ↦ ?_
      rcases hK_sub (hx_eq ▸ hzK) with hx_un | hw_un
      · obtain ⟨x', hx'I, h1 | ⟨w, _, hw_eq⟩⟩ := mem_iUnion₂.mp hx_un
        · exact ⟨x', hx'I, (mem_singleton_iff.mp h1).symm.trans hx_eq⟩
        · exact absurd hw_eq (GerlitsNagyBase.inl_ne_inr x w).symm
      · obtain ⟨w, _, hwn⟩ := mem_iUnion₂.mp hw_un
        exact absurd (mem_singleton_iff.mp hwn) (GerlitsNagyBase.inl_ne_inr x w)
    have hfin_k : {k : ℕ | t₁ k ∈ (↑) '' K}.Finite := by
      refine ((hK_inl_fin.image (fun z : GerlitsNagyBase X ↦ (z : GerlitsNagySpace X))).preimage
        ht₁_inj.injOn).subset fun k ⟨y, hyK, hy_eq⟩ ↦ ?_
      obtain ⟨x, hx_eq⟩ := (e k).2.2
      exact ⟨y, ⟨hyK, ⟨x, (OnePoint.coe_injective (hy_eq.trans hx_eq.symm)).symm⟩⟩, hy_eq⟩
    obtain ⟨N, hN⟩ := exists_forall_ge_notMem_of_finite hfin_k
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    cases htk : t₁ k using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe y => exact Or.inl ⟨y, fun hyK ↦ hN k hk ⟨y, hyK, htk.symm⟩, rfl⟩

private lemma isAlphaOneSpace_gerlitsNagySpace_of_forall_measurable_nat
    (X : Set (ℕ → Bool)) [MeasurableSpace X] [BorelSpace X]
    (hbdd : ∀ g : X → ℕ → ℕ, Measurable g → Topology.IsEventuallyBoundedSeq (range g)) :
    IsAlphaOneSpace (GerlitsNagySpace X) := by
  classical
  rw [isAlphaOneSpace_iff]; intro s p hs
  induction p using OnePoint.rec with
  | coe y =>
    rcases y with ⟨x | w⟩
    · choose M hM using fun n : ℕ ↦ eventually_atTop.mp ((hs n).eventually
        ((OnePoint.isOpen_image_coe.mpr (isOpen_gerlitsNagyBasicNhds x
          (finite_length_le_list_bool n))).mem_nhds ⟨_, Or.inl rfl, rfl⟩))
      refine ⟨seqDirectSum fun n m ↦ s n (m + M n), tendsto_seqDirectSum_iff.mpr
        ⟨fun n ↦ (hs n).comp (tendsto_add_atTop_nat (M n)), fun U hU ↦ ?_⟩,
        finite_sdiff_range_seqDirectSum_tail s M⟩
      rw [OnePoint.nhds_coe_eq, Filter.mem_map] at hU
      obtain ⟨F, hF, hFU⟩ := mem_nhds_gerlitsNagyBase_inl_iff.mp hU
      refine eventually_atTop.mpr
        ⟨(hF.toFinset.image List.length).sup id + 1, fun n hn _ ⟨m, hm⟩ ↦ ?_⟩
      obtain ⟨z₀, hz₀, hz_eq⟩ := hM n (m + M n) (Nat.le_add_left _ _)
      dsimp only at hm; rw [← hm, ← hz_eq]
      rcases hz₀ with hz1 | ⟨w, ⟨hwx, hw_len⟩, rfl⟩
      · exact hFU (Or.inl hz1)
      · refine hFU (Or.inr ⟨w, ⟨hwx, fun hwF ↦ ?_⟩, rfl⟩)
        have hw_le : w.length < (hF.toFinset.image List.length).sup id + 1 := Nat.lt_succ_of_le
          (Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨w, hF.mem_toFinset.mpr hwF, rfl⟩))
        dsimp only [mem_ofPred_eq] at hw_len; omega
    · let ptW : GerlitsNagySpace X := (GerlitsNagyBase.inr w : GerlitsNagyBase X)
      have hopen : IsOpen ({ptW}) := by
        rw [← image_singleton]
        exact OnePoint.isOpen_image_coe.mpr fun x h ↦
          absurd (mem_singleton_iff.mp h) (GerlitsNagyBase.inl_ne_inr x w)
      refine ⟨fun _ ↦ ptW, tendsto_const_nhds, fun n ↦ ?_⟩
      obtain ⟨M, hM⟩ := eventually_atTop.mp ((hs n).eventually (hopen.mem_nhds rfl))
      exact ((finite_lt_nat M).image (s n)).subset fun _ ⟨⟨m, hm_eq⟩, hnot⟩ ↦
        ⟨m, not_le.mp fun hge ↦ hnot ⟨0, hm_eq ▸ (mem_singleton_iff.mp (hM m hge)).symm⟩, hm_eq⟩
  | infty =>
    obtain ⟨t₁, ht₁_lim, ht₁_cov⟩ := exists_seq_tendsto_infty_covering_inl X s
    let toInr : List Bool → GerlitsNagySpace X := fun w ↦
      ((GerlitsNagyBase.inr w : GerlitsNagyBase X) : GerlitsNagySpace X)
    let I_inr : ℕ → Set ℕ := fun n ↦ {m : ℕ | s n m ∈ range toInr}
    have hsub_inr : ∀ n, (I_inr n).Infinite → ∃ (φ : ℕ → ℕ) (a : ℕ → List Bool),
        Function.Injective φ ∧ range φ = I_inr n ∧ ∀ m, s n (φ m) = toInr (a m) := fun n hinf ↦ by
      obtain ⟨φ, hφ_inj, hφ_rng⟩ := exists_enum_countable_infinite (Set.to_countable _) hinf
      choose a ha using fun m : ℕ ↦ (hφ_rng.subset ⟨m, rfl⟩ : s n (φ m) ∈ range toInr)
      exact ⟨φ, a, hφ_inj, hφ_rng, fun m ↦ (ha m).symm⟩
    choose φ_inr a_inr hφ_inj hφ_rng ha_eq using hsub_inr
    have ha_tendsto : ∀ n (hinf : (I_inr n).Infinite),
        Tendsto (fun m ↦ toInr (a_inr n hinf m)) atTop (nhds OnePoint.infty) := fun n hinf ↦ by
      have hφ_top : Tendsto (φ_inr n hinf) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun B ↦ by
          obtain ⟨M, hM⟩ := exists_forall_ge_notMem_of_finite
            ((finite_lt_nat B).preimage (hφ_inj n hinf).injOn)
          exact ⟨M, fun m hm ↦ not_lt.mp (hM m hm)⟩
      simpa [Function.comp_def, ha_eq n hinf] using (hs n).comp hφ_top
    have hfin_inr : ∀ (P : List Bool → Prop),
        (∀ n (hinf : (I_inr n).Infinite), {m | P (a_inr n hinf m)}.Finite) →
        ∀ n, ∃ M : ℕ, ∀ (hinf : (I_inr n).Infinite), ∀ m ≥ M, ¬ P (a_inr n hinf m) :=
      fun P hP n ↦ by
        by_cases hinf : (I_inr n).Infinite
        · obtain ⟨M, hM⟩ := exists_forall_ge_notMem_of_finite (hP n hinf)
          exact ⟨M, fun hinf' m hm ↦ Subsingleton.elim hinf' hinf ▸ hM m hm⟩
        · exact ⟨0, fun hinf' ↦ absurd hinf' hinf⟩
    have hex_x : ∀ (x : X) (n : ℕ), ∃ M : ℕ, ∀ (hinf : (I_inr n).Infinite),
        ∀ m ≥ M, x.1 ∉ PiNat.wordCylinder (a_inr n hinf m) := fun x ↦
      hfin_inr (fun w ↦ x.1 ∈ PiNat.wordCylinder w) fun n hinf ↦
        ((tendsto_coe_inr_infty_iff (X := X) (a_inr n hinf)).mp (ha_tendsto n hinf)).2 x
    let g : X → ℕ → ℕ := fun x n ↦ Nat.find (hex_x x n)
    have hg_meas : Measurable g := measurable_natSeq_of_measurableSet_le g fun n M ↦ by
      by_cases hinf : (I_inr n).Infinite
      · have heq : {x : X | g x n ≤ M} =
            ⋂ m ≥ M, {x : X | x.1 ∉ PiNat.wordCylinder (a_inr n hinf m)} := by
          ext x; simp only [mem_ofPred_eq, mem_iInter]
          exact ⟨fun hgm m hm ↦ Nat.find_spec (hex_x x n) hinf m (hgm.trans hm),
            fun hall ↦ Nat.find_min' (hex_x x n) fun hinf' m hm ↦
              Subsingleton.elim hinf' hinf ▸ hall m hm⟩
        exact heq ▸ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
          ((PiNat.isClopen_wordCylinder (a_inr n hinf m)).isClosed.measurableSet.compl).preimage
            continuous_subtype_val.measurable
      · have huniv : {x : X | g x n ≤ M} = univ := eq_univ_iff_forall.mpr fun x ↦
          Nat.find_min' (hex_x x n) fun hinf' ↦ absurd hinf' hinf
        rw [huniv]; exact MeasurableSet.univ
    obtain ⟨b₀, hb₀⟩ := Topology.isEventuallyBoundedSeq_iff.mp (hbdd g hg_meas)
    have hex_w : ∀ (w₀ : List Bool) (n : ℕ), ∃ M : ℕ, ∀ (hinf : (I_inr n).Infinite),
        ∀ m ≥ M, a_inr n hinf m ≠ w₀ := fun w₀ ↦
      hfin_inr (fun w ↦ w = w₀) fun n hinf ↦
        ((tendsto_coe_inr_infty_iff (X := X) (a_inr n hinf)).mp (ha_tendsto n hinf)).1 w₀
    let b : ℕ → ℕ := fun n ↦
      max (b₀ n) ((finite_length_le_list_bool n).toFinset.sup fun w ↦ Nat.find (hex_w w n))
    let row : ℕ → ℕ → GerlitsNagySpace X
      | 0, m => t₁ m
      | n + 1, m =>
        if hinf : (I_inr n).Infinite then toInr (a_inr n hinf (m + b n)) else OnePoint.infty
    let t : ℕ → GerlitsNagySpace X := seqDirectSum row
    have ht_lim : Tendsto t atTop (nhds OnePoint.infty) := by
      refine tendsto_seqDirectSum_iff.mpr ⟨?_, fun U hU ↦ ?_⟩
      · rintro (_ | n)
        · exact ht₁_lim
        · dsimp only [row]; split_ifs with hinf
          · exact (ha_tendsto n hinf).comp (tendsto_add_atTop_nat (b n))
          · exact tendsto_const_nhds
      · obtain ⟨K, ⟨_, hK_comp⟩, hKU⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hU
        obtain ⟨Ix, Iw, hK_sub⟩ := gerlitsNagyBase_compact_subcover hK_comp
        choose Nx hNx using fun x : Ix ↦ eventually_atTop.mp (hb₀ (g x.1) ⟨x.1, rfl⟩)
        refine eventually_atTop.mpr
          ⟨max (Finset.univ.sup Nx) (Iw.sup List.length) + 1, fun r hr _ ⟨m, hm⟩ ↦ hKU ?_⟩
        rcases r with _ | n; · omega
        rw [← hm]; dsimp only [row]; split_ifs with hinf
        · refine Or.inl ⟨GerlitsNagyBase.inr (a_inr n hinf (m + b n)), fun hyK ↦ ?_, rfl⟩
          rcases hK_sub hyK with hx_un | hw_un
          · obtain ⟨x, hxI, h1 | ⟨w, ⟨hwx, _⟩, hw_eq⟩⟩ := mem_iUnion₂.mp hx_un
            · exact absurd (mem_singleton_iff.mp h1) (GerlitsNagyBase.inl_ne_inr x _).symm
            · have hweq := GerlitsNagyBase.inr_inj.mp hw_eq; subst hweq
              exact Nat.find_spec (hex_x x n) hinf _
                ((hNx ⟨x, hxI⟩ n ((Finset.le_sup (f := Nx) (Finset.mem_univ ⟨x, hxI⟩)).trans
                  (by omega))).trans ((le_max_left _ _).trans (Nat.le_add_left _ _))) hwx
          · obtain ⟨w, hwI, hwn⟩ := mem_iUnion₂.mp hw_un
            exact Nat.find_spec (hex_w w n) hinf _ (((Finset.le_sup
              (f := fun w ↦ Nat.find (hex_w w n)) ((finite_length_le_list_bool n).mem_toFinset.mpr
                ((Finset.le_sup (f := List.length) hwI).trans (by omega)))).trans
              (le_max_right _ _)).trans (Nat.le_add_left _ _))
              (GerlitsNagyBase.inr_inj.mp (mem_singleton_iff.mp hwn))
        · exact Or.inr rfl
    let T : Set (GerlitsNagySpace X) := insert OnePoint.infty (range t)
    have h_not_inr : ∀ {n m : ℕ}, s n m ∉ range toInr → s n m ∈ T := fun {n m} hnot ↦ by
      cases hsm : s n m using OnePoint.rec with
      | infty => exact Or.inl rfl
      | coe y =>
        rcases y with ⟨x | w⟩
        · obtain ⟨k, hk⟩ := ht₁_cov ⟨mem_iUnion.mpr ⟨n, ⟨m, rfl⟩⟩, ⟨x, hsm.symm⟩⟩
          exact Or.inr ⟨Nat.pair 0 k, by simp [t, row, hk, hsm]⟩
        · exact absurd ⟨w, hsm.symm⟩ hnot
    refine ⟨t, ht_lim, fun n ↦ ?_⟩
    have hsubT : (range (s n) \ T).Finite := by
      by_cases hinf : (I_inr n).Infinite
      · refine ((finite_lt_nat (b n)).image fun j ↦ s n (φ_inr n hinf j)).subset
          fun _ ⟨⟨m, hm_eq⟩, hnot⟩ ↦ ?_
        have hm_I : m ∈ I_inr n := by by_contra hnotI; exact hnot (hm_eq ▸ h_not_inr hnotI)
        rw [← hφ_rng n hinf] at hm_I; obtain ⟨j, rfl⟩ := hm_I
        refine ⟨j, (not_le.mp fun hge ↦ hnot (Or.inr ⟨Nat.pair (n + 1) (j - b n), ?_⟩) : j < b n),
          hm_eq⟩
        dsimp only [t]; rw [seqDirectSum_pair]; dsimp only [row]
        split_ifs; rw [Nat.sub_add_cancel hge, ← ha_eq n hinf j, hm_eq]
      · exact ((not_infinite.mp hinf).image (s n)).subset fun _ ⟨⟨m, hm_eq⟩, hnot⟩ ↦
          ⟨m, by by_contra hnotI; exact hnot (hm_eq ▸ h_not_inr hnotI), hm_eq⟩
    exact (hsubT.union (finite_singleton OnePoint.infty)).subset fun z ⟨hzs, hzt⟩ ↦ by
      by_cases hinf_z : z = OnePoint.infty; · exact Or.inr hinf_z
      · exact Or.inl ⟨hzs, fun hT ↦ hT.elim hinf_z hzt⟩

/-- **Theorem 2.5**: For every subset $X \subseteq \{0,1\}^{\mathbb{N}}$ (equipped with the
induced subspace topology and Borel $\sigma$-algebra), the Gerlits--Nagy space $\mathrm{T}(X)$ has
Arhangel'ski\u{\i}'s $\alpha_1$ property if and only if every Borel measurable map
$X \to \mathbb{N}^{\mathbb{N}}$ has eventually bounded range. -/
theorem isAlphaOneSpace_gerlitsNagySpace_iff (X : Set (ℕ → Bool))
    [MeasurableSpace X] [BorelSpace X] :
    IsAlphaOneSpace (GerlitsNagySpace X) ↔
      ∀ g : X → ℕ → ℕ, Measurable g → Topology.IsEventuallyBoundedSeq (range g) := by
  refine ⟨fun hα ↦ ?_, isAlphaOneSpace_gerlitsNagySpace_of_forall_measurable_nat X⟩
  refine (hasSingleSelection_pointFiniteOpenCovers_iff_of_isRealSet
    (isRealSet_subtype_cantor X)).mp ?_
  classical
  have hcov_cyl : ∀ U : Set X, IsOpen U → ∃ 𝒲 : Set (List Bool),
      𝒲.Countable ∧ (∀ w ∈ 𝒲, (Subtype.val ⁻¹' PiNat.wordCylinder w : Set X).Nonempty) ∧
      (∀ w ∈ 𝒲, (Subtype.val ⁻¹' PiNat.wordCylinder w : Set X) ⊆ U) ∧
      (Pairwise fun w₁ w₂ : 𝒲 ↦ Disjoint (Subtype.val ⁻¹' PiNat.wordCylinder w₁.1 : Set X)
        (Subtype.val ⁻¹' PiNat.wordCylinder w₂.1)) ∧
      (⋃ w ∈ 𝒲, (Subtype.val ⁻¹' PiNat.wordCylinder w : Set X)) = U ∧ ∀ _ ∈ 𝒲, True := by
    intro U hU; obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨𝒲₀, h𝒲₀_cnt, h𝒲₀_sub, h𝒲₀_disj, h𝒲₀_un⟩ := exists_disjoint_wordCylinder_covering hVo
    refine ⟨{w ∈ 𝒲₀ | (Subtype.val ⁻¹' PiNat.wordCylinder w : Set X).Nonempty},
      h𝒲₀_cnt.mono fun _ hw ↦ hw.1, fun _ hw ↦ hw.2, fun _ hw ↦ preimage_mono (h𝒲₀_sub _ hw.1),
      fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hne ↦ (h𝒲₀_disj fun h : (⟨w₁, hw₁.1⟩ : 𝒲₀) = ⟨w₂, hw₂.1⟩ ↦
        hne (Subtype.ext (congrArg (Subtype.val : 𝒲₀ → List Bool) h))).preimage _,
      ?_, fun _ _ ↦ trivial⟩
    ext x; simp only [mem_iUnion, mem_preimage, exists_prop]
    refine ⟨fun ⟨w, hw, hxw⟩ ↦ h𝒲₀_sub w hw.1 hxw, fun hxV ↦ ?_⟩
    obtain ⟨w, hw₀, hxw⟩ := mem_iUnion₂.mp (h𝒲₀_un.symm ▸ hxV)
    exact ⟨w, ⟨hw₀, ⟨x, hxw⟩⟩, hxw⟩
  refine hasSingleSelection_pointFiniteOpenCovers_of_piece_decomp
    (fun w : List Bool ↦ (Subtype.val ⁻¹' PiNat.wordCylinder w : Set X)) (fun _ ↦ True) hcov_cyl
    fun 𝒜 h𝒜_cnt h𝒜_inf h𝒜_pf _ ↦ ?_
  choose a ha_inj ha_rng using fun n ↦ exists_enum_countable_infinite (h𝒜_cnt n) (h𝒜_inf n)
  let s : ℕ → ℕ → GerlitsNagySpace X := fun n m ↦
    ((GerlitsNagyBase.inr (a n m) : GerlitsNagyBase X) : GerlitsNagySpace X)
  obtain ⟨k, hk_lim⟩ := hα.exists_tail_tendsto_seqDirectSum s OnePoint.infty fun n ↦
    (tendsto_coe_inr_infty_iff_pointFinite_of_injective (X := X) (ha_inj n)).mpr fun x ↦
      ((h𝒜_pf n x).preimage (ha_inj n).injOn).subset
        fun m (hm : x.1 ∈ PiNat.wordCylinder (a n m)) ↦ ⟨(ha_rng n).subset ⟨m, rfl⟩, hm⟩
  have hs_eq : (seqDirectSum fun n m ↦ s n (m + k n)) = fun q ↦
      ((GerlitsNagyBase.inr (seqDirectSum (fun n m ↦ a n (m + k n)) q) :
        GerlitsNagyBase X) : GerlitsNagySpace X) :=
    funext fun q ↦ by simp only [seqDirectSum_def, s]
  exact ⟨a, k, ha_inj, ha_rng, ((tendsto_coe_inr_infty_iff (X := X)
    (seqDirectSum fun n m ↦ a n (m + k n))).mp (hs_eq ▸ hk_lim)).2⟩

/-- Positive witness: for every countable subset $X \subseteq \{0,1\}^{\mathbb{N}}$, the
Gerlits--Nagy space $\mathrm{T}(X)$ is an $\alpha_1$ space. -/
theorem isAlphaOneSpace_gerlitsNagySpace_of_countable (X : Set (ℕ → Bool)) (hX : X.Countable) :
    IsAlphaOneSpace (GerlitsNagySpace X) := by
  classical
  refine (isAlphaOneSpace_gerlitsNagySpace_iff X).mpr fun g _ ↦ ?_
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact Topology.isEventuallyBoundedSeq_iff.mpr ⟨fun _ ↦ 0, by rintro _ ⟨x, _⟩; exact x.2.elim⟩
  · have : Countable X := hX.to_subtype
    have : Nonempty X := hne.to_subtype
    obtain ⟨s, hs⟩ := exists_surjective_nat X
    refine Topology.isEventuallyBoundedSeq_iff.mpr
      ⟨fun n ↦ (Finset.range (n + 1)).sup (fun k ↦ g (s k) n), ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨k, rfl⟩ := hs x
    exact eventually_atTop.mpr ⟨k, fun n hn ↦
      Finset.le_sup (f := fun k ↦ g (s k) n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))⟩

/-- Positive witness on a concrete infinite countable subset of $\{0,1\}^{\mathbb{N}}$:
$\mathrm{T}(\{\mathbf{1}_{< n} : n \in \mathbb{N}\})$ is an $\alpha_1$ space. -/
theorem isAlphaOneSpace_gerlitsNagySpace_range_lt :
    IsAlphaOneSpace (GerlitsNagySpace (Set.range fun n m ↦ decide (m < n))) :=
  isAlphaOneSpace_gerlitsNagySpace_of_countable _ (Set.countable_range _)

/-- Negative witness: $\mathrm{T}(\{0,1\}^{\mathbb{N}})$ is not an $\alpha_1$ space. -/
theorem not_isAlphaOneSpace_gerlitsNagySpace_univ :
    ¬ IsAlphaOneSpace (GerlitsNagySpace (Set.univ : Set (ℕ → Bool))) := fun hα ↦ by
  classical
  let g : ↥(Set.univ : Set (ℕ → Bool)) → ℕ → ℕ := fun x n ↦
    if h : ∃ m : ℕ, x.1 (Nat.pair n m) = true then Nat.find h else 0
  have hg_meas : Measurable g := measurable_natSeq_of_measurableSet_le g fun n M ↦ by
    have heq : {x : ↥(Set.univ : Set (ℕ → Bool)) | g x n ≤ M} =
        (⋃ m ≤ M, (fun x : ↥(Set.univ : Set (ℕ → Bool)) ↦ x.1 (Nat.pair n m)) ⁻¹' {true}) ∪
          (⋂ m : ℕ,
            (fun x : ↥(Set.univ : Set (ℕ → Bool)) ↦ x.1 (Nat.pair n m)) ⁻¹' {false}) := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_iInter, mem_preimage, mem_singleton_iff]
      constructor
      · intro hle
        by_cases hex : ∃ m : ℕ, x.1 (Nat.pair n m) = true
        · refine Or.inl ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
          simpa [g, hex] using hle
        · push Not at hex
          exact Or.inr fun m ↦ Bool.eq_false_iff.mpr (hex m)
      · rintro (⟨m, hm, hxm⟩ | hall)
        · have hex : ∃ m : ℕ, x.1 (Nat.pair n m) = true := ⟨m, hxm⟩
          simp only [g, hex, ↓reduceDIte]
          exact (Nat.find_min' hex hxm).trans hm
        · have hnot : ¬ ∃ m : ℕ, x.1 (Nat.pair n m) = true := by
            rintro ⟨m, hm⟩; exact absurd (hm.symm.trans (hall m)) (by decide)
          simp only [g, hnot, ↓reduceDIte]; exact Nat.zero_le M
    rw [heq]
    refine MeasurableSet.union (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ ?_)
      (MeasurableSet.iInter fun m ↦ ?_)
    · exact ((isClosed_singleton (x := true)).preimage
        ((continuous_apply (Nat.pair n m)).comp continuous_subtype_val)).measurableSet
    · exact ((isClosed_singleton (x := false)).preimage
        ((continuous_apply (Nat.pair n m)).comp continuous_subtype_val)).measurableSet
  have hbdd := (isAlphaOneSpace_gerlitsNagySpace_iff Set.univ).mp hα g hg_meas
  obtain ⟨b₀, hb₀⟩ := Topology.isEventuallyBoundedSeq_iff.mp hbdd
  let x₀ : ↥(Set.univ : Set (ℕ → Bool)) :=
    ⟨fun k ↦ decide ((Nat.unpair k).2 = b₀ (Nat.unpair k).1 + 1), trivial⟩
  have hgx₀ : g x₀ = fun n ↦ b₀ n + 1 := funext fun n ↦ by
    have hex : ∃ m : ℕ, x₀.1 (Nat.pair n m) = true :=
      ⟨b₀ n + 1, by simp [x₀, Nat.unpair_pair]⟩
    simp only [g, hex, ↓reduceDIte]
    exact (Nat.find_eq_iff _).mpr
      ⟨by simp [x₀, Nat.unpair_pair], fun m hm ↦ by simp [x₀, Nat.unpair_pair, hm.ne]⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb₀ (g x₀) ⟨x₀, rfl⟩)
  exact Nat.not_succ_le_self (b₀ N) (by simpa [hgx₀] using hN N le_rfl)

end GerlitsNagy

end Papers.arxiv_2301_13158
