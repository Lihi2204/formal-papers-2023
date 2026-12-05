module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younjin Kim, Jihye Kwon, Hyang-Sook Lee,
   "On Ideal Secret-Sharing Schemes for $k$-homogeneous access structures", arXiv:2309.07479,
   https://arxiv.org/abs/2309.07479. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_07479/README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import TauCeti.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Uniform

/-!
# Access Structures, $k$-Homogeneity, Thresholds, and Weight Invariants

Formalizes Section 3 (excluding participant reduction, which lives in
`ReducedAccessStructures.lean`), Section 3.1, Section 3.2, and the Section 4 counting invariants of
Younjin Kim, Jihye Kwon, and Hyang-Sook Lee (`arXiv:2309.07479v1`) on top of the canonical carrier
`SecretSharing.AccessStructure`:

- Minimal authorized coalitions (`minimalAuthorized`), essential participants (`IsEssential`), and
  extensionality (`ext_iff_minimalAuthorized`).
- $k$-homogeneous access structures (`IsKHomogeneous`) and their 1-to-1 bijection with
  `TauCeti.UniformHypergraph` (`toUniformHypergraph`, `ofUniformHypergraph`).
- $(k, n)$-threshold (`SecretSharing.AccessStructure.threshold`) and induced (`induce`) access
  structures.
- Vector space access structures (`IsVectorSpaceAccessStructure`).
- Subset-weight counting invariants $w(Q, \Gamma)$ (`wCount`) and $\Omega(m, \Gamma)$ (`omegaSet`).
-/

public section

namespace SecretSharing

/-- A monotone access structure on participant set `P`. -/
structure AccessStructure (P : Type*) where
  /-- The set of authorized coalitions. -/
  authorized : Set (Finset P)
  /-- Upward closure (monotonicity) of authorized coalitions. -/
  mono' : ∀ ⦃A B : Finset P⦄, A ⊆ B → A ∈ authorized → B ∈ authorized

namespace AccessStructure

variable {P : Type*}

instance : SetLike (AccessStructure P) (Finset P) where
  coe Γ := Γ.authorized
  coe_injective := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl

theorem ext_iff {Γ₁ Γ₂ : AccessStructure P} : Γ₁ = Γ₂ ↔ Γ₁.authorized = Γ₂.authorized :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases Γ₁; cases Γ₂; cases h; rfl⟩

@[simp]
theorem mem_authorized {Γ : AccessStructure P} {A : Finset P} :
    A ∈ Γ.authorized ↔ A ∈ Γ := Iff.rfl

theorem mono (Γ : AccessStructure P) {A B : Finset P} (hAB : A ⊆ B) (hA : A ∈ Γ) : B ∈ Γ :=
  Γ.mono' hAB hA

/-- `M` is a minimal authorized coalition of `Γ`. -/
@[expose] def IsMinimalAuthorized (Γ : AccessStructure P) (M : Finset P) : Prop :=
  M ∈ Γ ∧ ∀ B ⊂ M, B ∉ Γ

theorem isMinimalAuthorized_iff {Γ : AccessStructure P} {M : Finset P} :
    Γ.IsMinimalAuthorized M ↔ M ∈ Γ ∧ ∀ B ⊂ M, B ∉ Γ := Iff.rfl

/-- Finset of all minimal authorized coalitions of `Γ` on a finite participant set. -/
@[expose] noncomputable def minimalAuthorized [Fintype P] (Γ : AccessStructure P) :
    Finset (Finset P) := by
  classical exact Finset.univ.filter fun M ↦ Γ.IsMinimalAuthorized M

theorem mem_minimalAuthorized [Fintype P] (Γ : AccessStructure P) (M : Finset P) :
    M ∈ Γ.minimalAuthorized ↔ Γ.IsMinimalAuthorized M := by
  classical simp [minimalAuthorized]

theorem exists_isMinimalAuthorized_subset (Γ : AccessStructure P) {A : Finset P} (hA : A ∈ Γ) :
    ∃ M ⊆ A, Γ.IsMinimalAuthorized M := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hmin : ∀ B ⊂ A, B ∉ Γ
    · exact ⟨A, Finset.Subset.rfl, hA, hmin⟩
    · push Not at hmin
      obtain ⟨B, hBA, hB⟩ := hmin
      obtain ⟨M, hMB, hM⟩ := ih B hBA hB
      exact ⟨M, hMB.trans hBA.subset, hM⟩

theorem mem_iff_exists_isMinimalAuthorized_subset (Γ : AccessStructure P) (A : Finset P) :
    A ∈ Γ ↔ ∃ M ⊆ A, Γ.IsMinimalAuthorized M :=
  ⟨fun hA ↦ Γ.exists_isMinimalAuthorized_subset hA,
    fun ⟨_, hMA, hM⟩ ↦ Γ.mono hMA hM.1⟩

/-- Participant `p` is essential for `Γ` if there is an unauthorized coalition that becomes
authorized upon adding `p`. -/
@[expose] def IsEssential [DecidableEq P] (Γ : AccessStructure P) (p : P) : Prop :=
  ∃ A : Finset P, p ∉ A ∧ insert p A ∈ Γ ∧ A ∉ Γ

theorem isEssential_iff_exists_isMinimalAuthorized [DecidableEq P] (Γ : AccessStructure P)
    (p : P) : Γ.IsEssential p ↔ ∃ M, Γ.IsMinimalAuthorized M ∧ p ∈ M := by
  constructor
  · rintro ⟨A, hpA, hins, hA⟩
    obtain ⟨M, hMsub, hMmin⟩ := Γ.exists_isMinimalAuthorized_subset hins
    refine ⟨M, hMmin, ?_⟩
    by_contra hpM
    have hMA : M ⊆ A := fun x hx ↦
      (Finset.mem_insert.mp (hMsub hx)).resolve_left (fun h ↦ hpM (h ▸ hx))
    exact hA (Γ.mono hMA hMmin.1)
  · rintro ⟨M, hMmin, hpM⟩
    refine ⟨M.erase p, Finset.notMem_erase p M, ?_, ?_⟩
    · rw [Finset.insert_erase hpM]; exact hMmin.1
    · exact hMmin.2 (M.erase p) (Finset.erase_ssubset hpM)

/-- The `(k, |P|)`-threshold access structure on `P`. -/
@[expose] def threshold (P : Type*) (k : ℕ) : AccessStructure P where
  authorized := { A : Finset P | k ≤ A.card }
  mono' _ _ hAB hA := hA.trans (Finset.card_le_card hAB)

@[simp]
theorem mem_threshold {t : ℕ} {A : Finset P} :
    A ∈ threshold P t ↔ t ≤ A.card := Iff.rfl

theorem isMinimalAuthorized_threshold_iff {k : ℕ} {A : Finset P} :
    (threshold P k).IsMinimalAuthorized A ↔ A.card = k := by
  rw [isMinimalAuthorized_iff, mem_threshold]
  constructor
  · rintro ⟨hk, hmin⟩
    by_contra hne
    have hlt : k < A.card := lt_of_le_of_ne hk (Ne.symm hne)
    obtain ⟨B, hBA, hBk⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hlt)
    have hss : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr
      ⟨hBA, fun hEq ↦ by rw [hEq] at hBk; omega⟩
    exact hmin B hss (mem_threshold.mpr hBk.ge)
  · intro hcard
    refine ⟨hcard.ge, fun B hBA hB ↦ ?_⟩
    have hlt := Finset.card_lt_card hBA
    rw [mem_threshold] at hB
    omega

end AccessStructure

end SecretSharing

namespace Papers.arxiv_2309_07479

open Finset SecretSharing

/-! ### 1. Bridges on `SecretSharing.AccessStructure` -/

section Basic

variable {P : Type*}

/-- On a finite participant set `P`, `p` is essential for `Γ` iff `p` belongs to some coalition in
`Γ.minimalAuthorized`. -/
theorem isEssential_iff_exists_minimalAuthorized [Fintype P] [DecidableEq P]
    (Γ : AccessStructure P) (p : P) :
    Γ.IsEssential p ↔ ∃ M ∈ Γ.minimalAuthorized, p ∈ M := by
  simp only [AccessStructure.isEssential_iff_exists_isMinimalAuthorized,
    AccessStructure.mem_minimalAuthorized]

/-- On a nonempty participant set `P`, if every participant is essential for `Γ`, then `∅ ∉ Γ`. -/
theorem forall_isEssential_empty_notMem [Nonempty P] [DecidableEq P] {Γ : AccessStructure P}
    (hConn : ∀ p : P, Γ.IsEssential p) :
    (∅ : Finset P) ∉ Γ := by
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨A, _, _, hA⟩ := hConn p
  exact fun h0 ↦ hA (Γ.mono (empty_subset _) h0)

/-- An access structure on a finite participant set `P` is uniquely determined by
`Γ.minimalAuthorized`. -/
theorem ext_iff_minimalAuthorized [Fintype P] {Γ₁ Γ₂ : AccessStructure P} :
    Γ₁ = Γ₂ ↔ Γ₁.minimalAuthorized = Γ₂.minimalAuthorized := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ SetLike.ext fun A ↦ ?_⟩
  rw [Γ₁.mem_iff_exists_isMinimalAuthorized_subset, Γ₂.mem_iff_exists_isMinimalAuthorized_subset]
  simp only [← AccessStructure.mem_minimalAuthorized, h]

end Basic

/-! ### 2. $k$-Homogeneous Access Structures and Uniform Hypergraphs -/

section KHomogeneous

variable {P : Type*}

/-- An access structure `Γ` is *$k$-homogeneous* if every minimal authorized subset in
`Γ.minimalAuthorized` has cardinality exactly $k$. -/
@[expose] def IsKHomogeneous [Fintype P] (k : ℕ) (Γ : AccessStructure P) : Prop :=
  ∀ M ∈ Γ.minimalAuthorized, M.card = k

/-- Definitional unfolding of `IsKHomogeneous`. -/
lemma isKHomogeneous_def [Fintype P] (k : ℕ) (Γ : AccessStructure P) :
    IsKHomogeneous k Γ = ∀ M ∈ Γ.minimalAuthorized, M.card = k := rfl

/-- Characterization of `IsKHomogeneous`. -/
@[simp, grind =]
lemma isKHomogeneous_iff [Fintype P] {k : ℕ} {Γ : AccessStructure P} :
    IsKHomogeneous k Γ ↔ ∀ M ∈ Γ.minimalAuthorized, M.card = k := Iff.rfl

/-- Any `k`-homogeneous access structure with `1 ≤ k` excludes `∅`. -/
lemma IsKHomogeneous.empty_notMem [Fintype P] {k : ℕ} (hk : 1 ≤ k) {Γ : AccessStructure P}
    (h : IsKHomogeneous k Γ) :
    (∅ : Finset P) ∉ Γ := by
  intro h0
  obtain ⟨M, hM_sub, hM_min⟩ := Γ.exists_isMinimalAuthorized_subset h0
  have hMk := h M ((Γ.mem_minimalAuthorized M).mpr hM_min)
  rw [subset_empty.mp hM_sub, card_empty] at hMk
  omega

/-- In a $k$-homogeneous access structure, no subset of size strictly less than $k$ is authorized.
-/
lemma IsKHomogeneous.card_lt_notMem [Fintype P] {k : ℕ} {Γ : AccessStructure P}
    (h : IsKHomogeneous k Γ) {A : Finset P} (hcard : A.card < k) :
    A ∉ Γ := by
  intro hA
  obtain ⟨M, hMA, hM⟩ := Γ.exists_isMinimalAuthorized_subset hA
  have hMk : M.card = k := h M ((Γ.mem_minimalAuthorized M).mpr hM)
  have hle : M.card ≤ A.card := card_le_card hMA
  omega

/-- In a $k$-homogeneous access structure, a subset of size $k$ is authorized iff it belongs to
`Γ.minimalAuthorized`. -/
lemma IsKHomogeneous.mem_minimalAuthorized_iff_of_card_eq [Fintype P] {k : ℕ}
    {Γ : AccessStructure P} (h : IsKHomogeneous k Γ) {A : Finset P} (hcard : A.card = k) :
    A ∈ Γ.minimalAuthorized ↔ A ∈ Γ := by
  rw [AccessStructure.mem_minimalAuthorized, AccessStructure.isMinimalAuthorized_iff]
  refine ⟨fun hA ↦ hA.1, fun hA ↦ ⟨hA, fun B hBA ↦ ?_⟩⟩
  exact h.card_lt_notMem ((card_lt_card hBA).trans_eq hcard)

/-- In a $k$-homogeneous access structure, a subset `A` is authorized iff it contains an
authorized subset of cardinality $k$. -/
lemma IsKHomogeneous.mem_iff_exists_card_eq [Fintype P] {k : ℕ} {Γ : AccessStructure P}
    (h : IsKHomogeneous k Γ) (A : Finset P) :
    A ∈ Γ ↔ ∃ E ⊆ A, E.card = k ∧ E ∈ Γ := by
  rw [Γ.mem_iff_exists_isMinimalAuthorized_subset A]
  refine ⟨fun ⟨M, hMA, hM⟩ ↦
      ⟨M, hMA, h M ((Γ.mem_minimalAuthorized M).mpr hM), hM.1⟩,
    fun ⟨E, hEA, hEk, hE⟩ ↦
      ⟨E, hEA, (Γ.mem_minimalAuthorized E).mp
        ((h.mem_minimalAuthorized_iff_of_card_eq hEk).mpr hE)⟩⟩

/-- The $k$-uniform hypergraph $\mathcal{H} = (\mathcal{P}, \Gamma_0)$ associated to a
$k$-homogeneous access structure `Γ`. -/
@[expose] noncomputable def toUniformHypergraph [Fintype P] {k : ℕ} (Γ : AccessStructure P)
    (h : IsKHomogeneous k Γ) : TauCeti.UniformHypergraph k P where
  edges := Γ.minimalAuthorized
  edge_card := h

/-- The edges of `toUniformHypergraph Γ h` are `Γ.minimalAuthorized`. -/
@[simp]
lemma edges_toUniformHypergraph [Fintype P] {k : ℕ} (Γ : AccessStructure P)
    (h : IsKHomogeneous k Γ) :
    (toUniformHypergraph Γ h).edges = Γ.minimalAuthorized := rfl

/-- The $k$-homogeneous access structure generated by a $k$-uniform hypergraph `H`. -/
@[expose] def ofUniformHypergraph {k : ℕ} (H : TauCeti.UniformHypergraph k P) :
    AccessStructure P where
  authorized := { A : Finset P | ∃ e ∈ H.edges, e ⊆ A }
  mono' := by
    rintro A B hAB ⟨e, he, heA⟩
    exact ⟨e, he, heA.trans hAB⟩

/-- Membership in `ofUniformHypergraph H`. -/
@[simp, grind =]
lemma mem_ofUniformHypergraph {k : ℕ} (H : TauCeti.UniformHypergraph k P) {A : Finset P} :
    A ∈ ofUniformHypergraph H ↔ ∃ e ∈ H.edges, e ⊆ A :=
  Iff.rfl

/-- When `1 ≤ k`, `∅ ∉ ofUniformHypergraph H`. -/
lemma ofUniformHypergraph_empty_notMem {k : ℕ} (hk : 1 ≤ k)
    (H : TauCeti.UniformHypergraph k P) :
    (∅ : Finset P) ∉ ofUniformHypergraph H := by
  rintro ⟨e, he, he0⟩
  have hc := H.edge_card e he
  rw [subset_empty.mp he0, card_empty] at hc
  omega

/-- The minimal authorized subsets of `ofUniformHypergraph H` are precisely `H.edges`. -/
@[simp]
theorem minimalAuthorized_ofUniformHypergraph [Fintype P] {k : ℕ}
    (H : TauCeti.UniformHypergraph k P) :
    (ofUniformHypergraph H).minimalAuthorized = H.edges := by
  ext A
  rw [AccessStructure.mem_minimalAuthorized, AccessStructure.isMinimalAuthorized_iff,
    mem_ofUniformHypergraph]
  refine ⟨fun ⟨⟨e, he, heA⟩, hmin⟩ ↦ ?_,
    fun hA ↦ ⟨⟨A, hA, Subset.rfl⟩, fun B hBA hB ↦ ?_⟩⟩
  · by_cases hEq : e = A
    · exact hEq ▸ he
    · exact absurd ((mem_ofUniformHypergraph H).mpr ⟨e, he, Subset.rfl⟩)
        (hmin e (Finset.ssubset_iff_subset_ne.mpr ⟨heA, hEq⟩))
  · rcases (mem_ofUniformHypergraph H).mp hB with ⟨e, he, heB⟩
    have h1 := H.edge_card e he
    have h2 := H.edge_card A hA
    have hlt := card_lt_card hBA
    have hle := card_le_card heB
    omega

/-- The access structure generated by a $k$-uniform hypergraph is $k$-homogeneous. -/
theorem ofUniformHypergraph_isKHomogeneous [Fintype P] {k : ℕ}
    (H : TauCeti.UniformHypergraph k P) :
    IsKHomogeneous k (ofUniformHypergraph H) := by
  intro M hM
  rw [minimalAuthorized_ofUniformHypergraph] at hM
  exact H.edge_card M hM

/-- Round-trip identity from `TauCeti.UniformHypergraph` to `AccessStructure` and back. -/
@[simp]
theorem toUniformHypergraph_ofUniformHypergraph [Fintype P] {k : ℕ}
    (H : TauCeti.UniformHypergraph k P) :
    toUniformHypergraph (ofUniformHypergraph H)
      (ofUniformHypergraph_isKHomogeneous H) = H := by
  ext e
  simp

/-- Round-trip identity from a $k$-homogeneous `AccessStructure` to `TauCeti.UniformHypergraph`
and back. -/
@[simp]
theorem ofUniformHypergraph_toUniformHypergraph [Fintype P] {k : ℕ}
    (Γ : AccessStructure P) (h : IsKHomogeneous k Γ) :
    ofUniformHypergraph (toUniformHypergraph Γ h) = Γ := by
  rw [ext_iff_minimalAuthorized, minimalAuthorized_ofUniformHypergraph, edges_toUniformHypergraph]

end KHomogeneous

/-! ### 3. Threshold and Induced Access Structures -/

section ThresholdAndInduced

variable {P : Type*}

/-- For `1 ≤ k`, `∅ ∉ AccessStructure.threshold P k`. -/
lemma threshold_empty_notMem {k : ℕ} (hk : 1 ≤ k) :
    (∅ : Finset P) ∉ AccessStructure.threshold P k := by
  rw [AccessStructure.mem_threshold, card_empty]
  omega

/-- The minimal authorized subsets of `AccessStructure.threshold P k` are `univ.powersetCard k`. -/
@[simp]
theorem minimalAuthorized_threshold [Fintype P] (k : ℕ) :
    (AccessStructure.threshold P k).minimalAuthorized = univ.powersetCard k := by
  ext A
  rw [AccessStructure.mem_minimalAuthorized, AccessStructure.isMinimalAuthorized_threshold_iff,
    mem_powersetCard]
  exact ⟨fun h ↦ ⟨subset_univ A, h⟩, fun h ↦ h.2⟩

/-- The $(k, n)$-threshold access structure is $k$-homogeneous. -/
theorem threshold_isKHomogeneous [Fintype P] (k : ℕ) :
    IsKHomogeneous k (AccessStructure.threshold P k) := by
  intro M hM
  rw [minimalAuthorized_threshold] at hM
  exact (mem_powersetCard.mp hM).2

/-- The $k$-uniform hypergraph of `AccessStructure.threshold P k` is the complete $k$-uniform
hypergraph `TauCeti.UniformHypergraph.complete k P`. -/
theorem toUniformHypergraph_threshold [Fintype P] (k : ℕ) :
    toUniformHypergraph (AccessStructure.threshold P k) (threshold_isKHomogeneous k) =
      TauCeti.UniformHypergraph.complete k P := by
  classical
  ext e
  rw [TauCeti.UniformHypergraph.mem_edges_complete, edges_toUniformHypergraph,
    minimalAuthorized_threshold, mem_powersetCard]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨subset_univ e, h⟩⟩

/-- `Γ = AccessStructure.threshold P k` holds iff `∀ A : Finset P, A ∈ Γ ↔ k ≤ A.card`. -/
theorem eq_threshold_iff (Γ : AccessStructure P) (k : ℕ) :
    Γ = AccessStructure.threshold P k ↔ ∀ A : Finset P, A ∈ Γ ↔ k ≤ A.card := by
  rw [AccessStructure.ext_iff, Set.ext_iff]
  simp only [AccessStructure.mem_authorized, AccessStructure.mem_threshold]

/-- On a finite participant set `P`, `Γ = AccessStructure.threshold P k` iff
`Γ.minimalAuthorized = univ.powersetCard k`. -/
theorem eq_threshold_iff_minimalAuthorized [Fintype P] (Γ : AccessStructure P) (k : ℕ) :
    Γ = AccessStructure.threshold P k ↔ Γ.minimalAuthorized = univ.powersetCard k := by
  rw [ext_iff_minimalAuthorized, minimalAuthorized_threshold]

/-- The induced access structure $\Gamma(S)$ on a subset of participants $S \subseteq \mathcal{P}$.
-/
@[expose] def induce [DecidableEq P] (Γ : AccessStructure P) (S : Finset P) :
    AccessStructure ↥S where
  authorized := { A : Finset ↥S | A.image Subtype.val ∈ Γ }
  mono' _ _ hAB hA := Γ.mono (image_subset_image hAB) hA

/-- Membership characterization of `induce Γ S`. -/
@[simp, grind =]
lemma mem_induce [DecidableEq P] {Γ : AccessStructure P} {S : Finset P} {A : Finset ↥S} :
    A ∈ induce Γ S ↔ A.image Subtype.val ∈ Γ :=
  Iff.rfl

/-- Membership characterization of `(induce Γ S).minimalAuthorized`. -/
@[grind =]
lemma mem_induce_minimalAuthorized [Fintype P] [DecidableEq P]
    {Γ : AccessStructure P} {S : Finset P} {M : Finset ↥S} :
    M ∈ (induce Γ S).minimalAuthorized ↔ M.image Subtype.val ∈ Γ.minimalAuthorized := by
  rw [AccessStructure.mem_minimalAuthorized, AccessStructure.isMinimalAuthorized_iff,
    mem_induce, AccessStructure.mem_minimalAuthorized, AccessStructure.isMinimalAuthorized_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin B hBM ↦ ?_, fun hmin B hBM ↦ ?_⟩
  · have hBS : B ⊆ S := hBM.1.trans (image_subset_iff.mpr fun x _ ↦ x.2)
    let B' : Finset ↥S := univ.filter (fun x : ↥S ↦ x.1 ∈ B)
    have hB'_img : B'.image Subtype.val = B := by
      ext x
      simp only [B', mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hBS hx⟩, hx, rfl⟩⟩
    have hB'M : B' ⊂ M := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ ?_, fun hEq ↦ hBM.2 (by rw [← hB'_img, hEq])⟩
      have hxB : x.1 ∈ B := (mem_filter.mp hx).2
      obtain ⟨y, hyM, hyx⟩ := mem_image.mp (hBM.1 hxB)
      exact Subtype.ext hyx ▸ hyM
    have hnot := hmin B' hB'M
    rwa [mem_induce, hB'_img] at hnot
  · have hsub : B.image Subtype.val ⊂ M.image Subtype.val :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨image_subset_image hBM.1, fun hEq ↦ hBM.2 (image_injective Subtype.val_injective hEq).ge⟩
    have hnot := hmin (B.image Subtype.val) hsub
    rwa [← mem_induce] at hnot

/-- Induction preserves $k$-homogeneity. -/
theorem induce_isKHomogeneous [Fintype P] [DecidableEq P] {k : ℕ} {Γ : AccessStructure P}
    (h : IsKHomogeneous k Γ) (S : Finset P) :
    IsKHomogeneous k (induce Γ S) := by
  intro M hM
  rw [mem_induce_minimalAuthorized] at hM
  have hc := h (M.image Subtype.val) hM
  rwa [card_image_of_injective _ Subtype.val_injective] at hc

/-- `induce Γ S` is `(k, |S|)`-threshold (for `k`-homogeneous `Γ`) iff every `k`-subset of `S` is
authorized in `Γ`. -/
theorem induce_eq_threshold_iff [Fintype P] [DecidableEq P] {k : ℕ} {Γ : AccessStructure P}
    (h : IsKHomogeneous k Γ) (S : Finset P) :
    induce Γ S = AccessStructure.threshold ↥S k ↔ ∀ E ⊆ S, E.card = k → E ∈ Γ := by
  rw [eq_threshold_iff]
  refine ⟨fun hth E hES hEk ↦ ?_, fun hall A ↦ ?_⟩
  · let E' : Finset ↥S := univ.filter (fun x : ↥S ↦ x.1 ∈ E)
    have hE'_img : E'.image Subtype.val = E := by
      ext x
      simp only [E', mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hES hx⟩, hx, rfl⟩⟩
    have hE'_card : E'.card = k := by
      rw [← hE'_img, card_image_of_injective _ Subtype.val_injective] at hEk
      exact hEk
    have hq := (hth E').mpr (by omega)
    rwa [mem_induce, hE'_img] at hq
  · rw [mem_induce]
    refine ⟨fun hA ↦ ?_, fun hkA ↦ ?_⟩
    · by_contra hlt
      push Not at hlt
      have hcard : (A.image Subtype.val).card < k :=
        (card_image_of_injective _ Subtype.val_injective).trans_lt hlt
      exact h.card_lt_notMem hcard hA
    · obtain ⟨B, hBA, hBk⟩ := exists_subset_card_eq hkA
      have hB_img : B.image Subtype.val ⊆ S := image_subset_iff.mpr fun x _ ↦ x.2
      have hB_card : (B.image Subtype.val).card = k := by
        rwa [card_image_of_injective _ Subtype.val_injective]
      exact Γ.mono (image_subset_image hBA) (hall (B.image Subtype.val) hB_img hB_card)

end ThresholdAndInduced

/-! ### 4. Vector Space Access Structures -/

section VectorSpace

variable {P : Type*}

/-- An access structure `Γ` on `P` is a *vector space access structure* if there exist a finite
field $K$, a $K$-vector space $E$, and a map $f : \mathcal{P} \cup \{D\} \to E \setminus \{0\}$
(modeled via `Option P` with `none` as the dealer $D$ and `some p` as participant $p$) such that
for every $A \subseteq \mathcal{P}$, $A \in \Gamma$ iff $f(D) \in \mathrm{span}_K(f(A))$. -/
@[expose] def IsVectorSpaceAccessStructure (Γ : AccessStructure P) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K) (E : Type) (_ : AddCommGroup E) (_ : Module K E)
    (f : Option P → E),
    (∀ x : Option P, f x ≠ 0) ∧
    ∀ A : Finset P, A ∈ Γ ↔
      f none ∈ Submodule.span K (f '' (some '' (A : Set P)))

/-- Definitional unfolding of `IsVectorSpaceAccessStructure`. -/
lemma isVectorSpaceAccessStructure_def (Γ : AccessStructure P) :
    IsVectorSpaceAccessStructure Γ =
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (E : Type) (_ : AddCommGroup E) (_ : Module K E)
        (f : Option P → E),
        (∀ x : Option P, f x ≠ 0) ∧
        ∀ A : Finset P, A ∈ Γ ↔
          f none ∈ Submodule.span K (f '' (some '' (A : Set P))) := rfl

/-- Characterization of `IsVectorSpaceAccessStructure`. -/
@[simp, grind =]
lemma isVectorSpaceAccessStructure_iff {Γ : AccessStructure P} :
    IsVectorSpaceAccessStructure Γ ↔
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (E : Type) (_ : AddCommGroup E) (_ : Module K E)
        (f : Option P → E),
        (∀ x : Option P, f x ≠ 0) ∧
        ∀ A : Finset P, A ∈ Γ ↔
          f none ∈ Submodule.span K (f '' (some '' (A : Set P))) := Iff.rfl

/-- Every vector space access structure excludes `∅`. -/
lemma IsVectorSpaceAccessStructure.empty_notMem {Γ : AccessStructure P}
    (hVS : IsVectorSpaceAccessStructure Γ) :
    (∅ : Finset P) ∉ Γ := by
  obtain ⟨K, _, _, E, _, _, f, hf0, hspan⟩ := hVS
  rw [hspan ∅]
  simp only [coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot]
  exact hf0 none

end VectorSpace

/-! ### 5. Subset-Weight Counting Invariants `w(Q, Γ)` and `Ω(m, Γ)` -/

section WeightInvariants

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The number $w(Q, \Gamma)$ of minimal authorized subsets of `Γ` contained in a subset
$Q \subseteq \mathcal{P}$ (Section 4). -/
@[expose] noncomputable def wCount (Q : Finset P) (Γ : AccessStructure P) : ℕ :=
  (Γ.minimalAuthorized.filter (· ⊆ Q)).card

/-- Definitional unfolding of `wCount`. -/
lemma wCount_def (Q : Finset P) (Γ : AccessStructure P) :
    wCount Q Γ = (Γ.minimalAuthorized.filter (· ⊆ Q)).card := rfl

/-- The set $\Omega(m, \Gamma)$ of possible values of $w(Q, \Gamma)$ over all subsets
$Q \subseteq \mathcal{P}$ of cardinality $m$ (Section 4). -/
@[expose] noncomputable def omegaSet (m : ℕ) (Γ : AccessStructure P) : Finset ℕ :=
  ((univ : Finset P).powersetCard m).image (fun Q ↦ wCount Q Γ)

/-- Definitional unfolding of `omegaSet`. -/
lemma omegaSet_def (m : ℕ) (Γ : AccessStructure P) :
    omegaSet m Γ = ((univ : Finset P).powersetCard m).image (fun Q ↦ wCount Q Γ) := rfl

/-- Membership characterization of `omegaSet m Γ`. -/
@[simp, grind =]
lemma mem_omegaSet_iff {m : ℕ} {Γ : AccessStructure P} {r : ℕ} :
    r ∈ omegaSet m Γ ↔ ∃ Q : Finset P, Q.card = m ∧ wCount Q Γ = r := by
  simp [omegaSet, mem_powersetCard]

/-- For a $k$-homogeneous access structure `Γ` and any $(k+1)$-subset $Q$, `wCount Q Γ ≤ k + 1`. -/
lemma IsKHomogeneous.wCount_le_succ {k : ℕ} {Γ : AccessStructure P} (h : IsKHomogeneous k Γ)
    {Q : Finset P} (hQ : Q.card = k + 1) :
    wCount Q Γ ≤ k + 1 := by
  rw [wCount_def]
  have hsub : Γ.minimalAuthorized.filter (· ⊆ Q) ⊆ Q.powersetCard k := by
    intro M hM
    rw [mem_filter] at hM
    exact mem_powersetCard.mpr ⟨hM.2, h M hM.1⟩
  have hc := card_le_card hsub
  rw [card_powersetCard, hQ, Nat.choose_succ_self_right] at hc
  exact hc

/-- For a $k$-homogeneous access structure `Γ`, `wCount Q Γ = k + 1` on a $(k+1)$-subset $Q$ iff
every $k$-subset of $Q$ is authorized in `Γ`. -/
theorem IsKHomogeneous.wCount_eq_succ_iff {k : ℕ} {Γ : AccessStructure P}
    (h : IsKHomogeneous k Γ) {Q : Finset P} (hQ : Q.card = k + 1) :
    wCount Q Γ = k + 1 ↔ ∀ E ⊆ Q, E.card = k → E ∈ Γ := by
  rw [wCount_def]
  have hsub : Γ.minimalAuthorized.filter (· ⊆ Q) ⊆ Q.powersetCard k := by
    intro M hM
    rw [mem_filter] at hM
    exact mem_powersetCard.mpr ⟨hM.2, h M hM.1⟩
  have hcard_p : (Q.powersetCard k).card = k + 1 := by
    rw [card_powersetCard, hQ, Nat.choose_succ_self_right]
  constructor
  · intro hw E hEQ hEk
    have hEq : Γ.minimalAuthorized.filter (· ⊆ Q) = Q.powersetCard k :=
      eq_of_subset_of_card_le hsub (by omega)
    have hE_in : E ∈ Γ.minimalAuthorized.filter (· ⊆ Q) := by
      rw [hEq]
      exact mem_powersetCard.mpr ⟨hEQ, hEk⟩
    exact ((Γ.mem_minimalAuthorized E).mp (mem_filter.mp hE_in).1).1
  · intro hall
    have hEq : Γ.minimalAuthorized.filter (· ⊆ Q) = Q.powersetCard k := by
      apply Subset.antisymm hsub
      intro E hE
      rcases mem_powersetCard.mp hE with ⟨hEQ, hEk⟩
      exact mem_filter.mpr ⟨(h.mem_minimalAuthorized_iff_of_card_eq hEk).mpr (hall E hEQ hEk), hEQ⟩
    rw [hEq, hcard_p]

/-- If `wCount Q Γ = k + 1` on a $(k+1)$-subset `Q` of a $k$-homogeneous access structure `Γ`, then
`induce Γ Q` is `(k, k+1)`-threshold. -/
theorem IsKHomogeneous.wCount_eq_succ_iff_induce_threshold {k : ℕ}
    {Γ : AccessStructure P} (h : IsKHomogeneous k Γ) {Q : Finset P} (hQ : Q.card = k + 1) :
    wCount Q Γ = k + 1 ↔ induce Γ Q = AccessStructure.threshold ↥Q k := by
  rw [h.wCount_eq_succ_iff hQ, induce_eq_threshold_iff h Q]

/-- On a $(k+1)$-subset `Q` of a $k$-homogeneous access structure `Γ`, if
`k ∉ omegaSet (k + 1) Γ` and `wCount Q Γ ≠ k + 1`, then there exist at least two distinct
$k$-subsets of `Q` that are not authorized in `Γ`. -/
theorem IsKHomogeneous.exists_two_notMem_of_wCount_ne_succ {k : ℕ} {Γ : AccessStructure P}
    (h : IsKHomogeneous k Γ)
    (hk_not : k ∉ omegaSet (k + 1) Γ) {Q : Finset P} (hQ : Q.card = k + 1)
    (hne : wCount Q Γ ≠ k + 1) :
    ∃ E₁ ⊆ Q, ∃ E₂ ⊆ Q, E₁.card = k ∧ E₂.card = k ∧ E₁ ≠ E₂ ∧
      E₁ ∉ Γ ∧ E₂ ∉ Γ := by
  classical
  have hle : wCount Q Γ ≤ k + 1 := h.wCount_le_succ hQ
  have hnek : wCount Q Γ ≠ k := fun hw ↦ hk_not (mem_omegaSet_iff.mpr ⟨Q, hQ, hw⟩)
  have hlt : wCount Q Γ ≤ k - 1 := by omega
  let bad : Finset (Finset P) := (Q.powersetCard k).filter (fun E ↦ E ∉ Γ)
  have hsplit : (Q.powersetCard k).card = wCount Q Γ + bad.card := by
    have hfilt : Γ.minimalAuthorized.filter (· ⊆ Q) =
        (Q.powersetCard k).filter (fun E ↦ E ∈ Γ) := by
      ext E
      simp only [mem_filter, mem_powersetCard]
      refine ⟨fun ⟨hM, hMQ⟩ ↦ ⟨⟨hMQ, h E hM⟩, ((Γ.mem_minimalAuthorized E).mp hM).1⟩, ?_⟩
      rintro ⟨⟨hEQ, hEk⟩, hEq⟩
      exact ⟨(h.mem_minimalAuthorized_iff_of_card_eq hEk).mpr hEq, hEQ⟩
    rw [wCount_def, hfilt]
    exact (card_filter_add_card_filter_not (fun E ↦ E ∈ Γ)).symm
  have hcard_p : (Q.powersetCard k).card = k + 1 := by
    rw [card_powersetCard, hQ, Nat.choose_succ_self_right]
  have hbad_ge : 2 ≤ bad.card := by omega
  obtain ⟨E₁, hE₁, E₂, hE₂, hne12⟩ := one_lt_card.mp (by omega : 1 < bad.card)
  rcases mem_filter.mp hE₁ with ⟨hE₁p, hE₁q⟩
  rcases mem_filter.mp hE₂ with ⟨hE₂p, hE₂q⟩
  rcases mem_powersetCard.mp hE₁p with ⟨hE₁Q, hE₁k⟩
  rcases mem_powersetCard.mp hE₂p with ⟨hE₂Q, hE₂k⟩
  exact ⟨E₁, hE₁Q, E₂, hE₂Q, hE₁k, hE₂k, hne12, hE₁q, hE₂q⟩

/-- On a $(k+1)$-subset `Q` of a $k$-homogeneous access structure `Γ`, if `1 ∉ omegaSet (k + 1) Γ`
and one $k$-subset of `Q` is authorized, then at least two distinct $k$-subsets of `Q` are
authorized. -/
theorem IsKHomogeneous.exists_other_mem_of_one_notMem_omegaSet {k : ℕ}
    {Γ : AccessStructure P} (h : IsKHomogeneous k Γ)
    (h1_not : 1 ∉ omegaSet (k + 1) Γ) {Q : Finset P} (hQ : Q.card = k + 1)
    {E₁ : Finset P} (hE₁Q : E₁ ⊆ Q) (hE₁k : E₁.card = k) (hE₁q : E₁ ∈ Γ) :
    ∃ E₂ ⊆ Q, E₂.card = k ∧ E₂ ≠ E₁ ∧ E₂ ∈ Γ := by
  have hE₁_min : E₁ ∈ Γ.minimalAuthorized.filter (· ⊆ Q) :=
    mem_filter.mpr ⟨(h.mem_minimalAuthorized_iff_of_card_eq hE₁k).mpr hE₁q, hE₁Q⟩
  have hpos : 0 < wCount Q Γ := card_pos.mpr ⟨E₁, hE₁_min⟩
  have hne1 : wCount Q Γ ≠ 1 := fun hw ↦ h1_not (mem_omegaSet_iff.mpr ⟨Q, hQ, hw⟩)
  have hge2 : 1 < wCount Q Γ := by omega
  obtain ⟨M₁, hM₁, M₂, hM₂, hne⟩ := one_lt_card.mp hge2
  rcases mem_filter.mp hM₁ with ⟨hM₁m, hM₁Q⟩
  rcases mem_filter.mp hM₂ with ⟨hM₂m, hM₂Q⟩
  by_cases h1 : M₁ = E₁
  · exact ⟨M₂, hM₂Q, h M₂ hM₂m, Ne.symm (h1 ▸ hne), ((Γ.mem_minimalAuthorized M₂).mp hM₂m).1⟩
  · exact ⟨M₁, hM₁Q, h M₁ hM₁m, h1, ((Γ.mem_minimalAuthorized M₁).mp hM₁m).1⟩

/-- Non-vacuity sanity check: `AccessStructure.threshold (Fin 5) 3` is `3`-homogeneous,
has every participant essential, and has `omegaSet 4 Γ = {4}`. -/
example :
    let Γ := AccessStructure.threshold (Fin 5) 3
    IsKHomogeneous 3 Γ ∧ (∀ p : Fin 5, Γ.IsEssential p) ∧ omegaSet 4 Γ = {4} := by
  dsimp only
  refine ⟨threshold_isKHomogeneous 3, ?_, ?_⟩
  · intro p
    rw [isEssential_iff_exists_minimalAuthorized]
    obtain ⟨q, r, hpq, hpr, hqr⟩ : ∃ q r : Fin 5, p ≠ q ∧ p ≠ r ∧ q ≠ r := by
      fin_cases p <;> decide
    refine ⟨{p, q, r}, ?_, mem_insert_self p _⟩
    rw [minimalAuthorized_threshold, mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    rw [card_insert_of_notMem (by simp [hpq, hpr]), card_pair hqr]
  · ext r
    rw [mem_omegaSet_iff, mem_singleton]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      exact ((threshold_isKHomogeneous (P := Fin 5) 3).wCount_eq_succ_iff hQ).mpr
        fun E _ hEk ↦ AccessStructure.mem_threshold.mpr (by omega)
    · rintro rfl
      refine ⟨{0, 1, 2, 3}, by decide, ?_⟩
      exact ((threshold_isKHomogeneous (P := Fin 5) 3).wCount_eq_succ_iff
        (by decide : ({0, 1, 2, 3} : Finset (Fin 5)).card = 4)).mpr
        fun E _ hEk ↦ AccessStructure.mem_threshold.mpr (by omega)

end WeightInvariants

end Papers.arxiv_2309_07479
