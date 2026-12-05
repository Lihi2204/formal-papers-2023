module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Ignacio García-García, Daniel
   Marín-Aragón, Adrián Sánchez-Loureiro, Alberto Vigneron-Tenorio, "Some properties of affine
   $\mathcal C$-semigroups", arXiv:2305.05044, https://arxiv.org/abs/2305.05044. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05044.IrreducibleTree

/-!
# Rooted Tree Structure and Enumeration of Irreducible $\mathcal{C}$-Semigroups

This module completes Section 3 ("Trees of irreducible $\mathcal{C}$-semigroups") of
García-García, Marín-Aragón, Sánchez-Loureiro, and Vigneron-Tenorio (*Some properties of affine
$\mathcal{C}$-semigroups*, `arXiv:2305.05044`, lines 342–388):

- `irreducibleSet`: the vertex set $\mathfrak{I}(\mathbf{f})$ of irreducible
  $\mathcal{C}$-semigroups with Frobenius vector $\mathbf{f}$.
- `restrictedMinGens` and `restrictedMultiplicity`: the restricted minimal generating set
  $\Lambda_S \cap I_{\mathcal{C}}(\mathbf{f})$ and its $\preceq$-minimum $m_{\mathbf{f}}(S)$
  (correcting the unrestricted multiplicity $m(S) = \min_{\preceq} \Lambda_S$ when $\mathbf{f}$
  lies on a proper face of $\mathcal{C}$).
- `irreducibleTreeEdge` and `irreducibleTree_rooted_at_rootSemigroup` (**Theorem 12**): the
  directed graph $G_{\mathbf{f}} = (\mathfrak{I}(\mathbf{f}), E)$ is a
  rooted tree with root $S(\mathbf{f})$.
- `irreducibleChildCandidates`, `irreducibleChildren`, `irreducibleChildren_sound`, and
  `irreducibleChildren_complete` (**Algorithm 1**): exact
  characterization and finite computation of all children of a node $S \in \mathfrak{I}(\mathbf{f})$
  in the rooted tree.
-/

namespace Papers.arxiv_2305_05044

section

private lemma exists_minGen_relLe_of_mem {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) {t : Fin p → ℕ} (htS : t ∈ S) (ht0 : t ≠ 0) :
    ∃ x ∈ minGens S h.fg, relLe C x t := by
  have hcl : t ∈ AddSubmonoid.closure (minGens S h.fg : Set (Fin p → ℕ)) := by
    simpa [closure_minGens h.fg] using htS
  refine AddSubmonoid.closure_induction
    (motive := fun z _ ↦ z ≠ 0 → ∃ x ∈ minGens S h.fg, relLe C x z)
    (fun x hx _ ↦ ⟨x, Finset.mem_coe.mp hx, relLe_refl (zero_mem C) x⟩)
    (fun h0 ↦ (h0 rfl).elim) (fun a b ha hb iha ihb hab0 ↦ ?_) hcl ht0
  by_cases ha0 : a = 0
  · subst ha0
    rw [zero_add] at hab0 ⊢
    exact ihb hab0
  · obtain ⟨x, hx, hxa⟩ := iha ha0
    have hbC : b ∈ C := h.le (closure_minGens h.fg ▸ hb)
    exact ⟨x, hx, relLe_trans (fun _ hu _ hv ↦ add_mem hu hv) hxa
      (relLe_iff.mpr ⟨b, hbC, rfl⟩)⟩

private lemma pseudoFrobeniusSet_eq_of_isIrreduciblePF {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hSirr : IsIrreduciblePF C S m) (hf : IsFrobeniusVector C S m f) :
    pseudoFrobeniusSet C S = {f} ∨
      ∃ half : Fin p → ℕ, 2 • half = f ∧ pseudoFrobeniusSet C S = {f, half} := by
  obtain ⟨f₀, hf₀, hcases⟩ := (isIrreduciblePF_iff C S m).mp hSirr
  have heq : f₀ = f := hf₀.unique hf
  simpa [heq] using hcases

private lemma two_smul_lt_of_add_eq_of_lt {p : ℕ} (m : MonomialOrder (Fin p))
    {x y f : Fin p → ℕ} (hxy : x + y = f) (hx : ordSyn m f < 2 • ordSyn m x) :
    2 • ordSyn m y < ordSyn m f := by
  by_contra! hle
  have hsum : 2 • ordSyn m f < 2 • ordSyn m x + 2 • ordSyn m y := by
    rw [two_nsmul]
    exact add_lt_add_of_lt_of_le hx hle
  have heq : 2 • ordSyn m x + 2 • ordSyn m y = 2 • ordSyn m f := by
    rw [← smul_add, ← map_add, hxy]
  exact hsum.ne heq.symm

private lemma nsmul_ordSyn_lt_nsmul {p : ℕ} (m : MonomialOrder (Fin p)) {k : ℕ} (hk : 0 < k)
    {a b : Fin p → ℕ} (hlt : ordSyn m a < ordSyn m b) :
    k • ordSyn m a < k • ordSyn m b := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa using hlt
    · rw [succ_nsmul, succ_nsmul]
      exact add_lt_add (ih (Nat.pos_of_ne_zero hn0)) hlt

end

@[expose] public section

/-! ### Vertex set $\mathfrak{I}(\mathbf{f})$ and restricted multiplicity -/

/-- The set $\mathfrak{I}(\mathbf{f})$ of irreducible $\mathcal{C}$-semigroups with Frobenius
vector $\mathbf{f}$ with respect to a monomial order `m`. -/
def irreducibleSet {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p → ℕ) : Set (AddSubmonoid (Fin p → ℕ)) :=
  {S | IsCSemigroup C S ∧ IsFrobeniusVector C S m f ∧ IsIrreduciblePF C S m}

/-- Membership in `irreducibleSet C m f`. -/
lemma mem_irreducibleSet_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p → ℕ} {S : AddSubmonoid (Fin p → ℕ)} :
    S ∈ irreducibleSet C m f ↔
      IsCSemigroup C S ∧ IsFrobeniusVector C S m f ∧ IsIrreduciblePF C S m :=
  Iff.rfl

/-- The root semigroup belongs to `irreducibleSet C m f` whenever `f ∈ C` and `f ≠ 0`. -/
lemma rootSemigroup_mem_irreducibleSet {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerCone C) (m : MonomialOrder (Fin p)) {f : Fin p → ℕ} (hfC : f ∈ C)
    (hf0 : f ≠ 0) :
    rootSemigroup C m f hf0 ∈ irreducibleSet C m f :=
  ⟨isCSemigroup_rootSemigroup hC m hf0, isFrobeniusVector_rootSemigroup m m hfC hf0,
    rootSemigroup_isIrreduciblePF hC m hfC hf0⟩

/-- The set $\Lambda_S \cap I_{\mathcal{C}}(\mathbf{f})$ of minimal generators of `S` lying
$\le_{\mathcal{C}}$-below `f`. -/
noncomputable def restrictedMinGens {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (hS : S.FG) (f : Fin p → ℕ) : Finset (Fin p → ℕ) := by
  classical
  exact (minGens S hS).filter fun x ↦ relLe C x f

/-- Membership in `restrictedMinGens C S hS f`. -/
@[simp]
lemma mem_restrictedMinGens_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {hS : S.FG} {f x : Fin p → ℕ} :
    x ∈ restrictedMinGens C S hS f ↔ x ∈ minGens S hS ∧ relLe C x f := by
  classical
  simp [restrictedMinGens]

/-- Every element of `restrictedMinGens C S hS f` lies in `idealCone C f`. -/
lemma mem_idealCone_of_mem_restrictedMinGens {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) {f x : Fin p → ℕ} (hx : x ∈ restrictedMinGens C S h.fg f) :
    x ∈ idealCone C f := by
  obtain ⟨hx_min, hx_le⟩ := mem_restrictedMinGens_iff.mp hx
  exact mem_idealCone_iff.mpr ⟨h.le ((mem_minGens_iff h.fg).mp hx_min).1, hx_le⟩

/-- The restricted multiplicity $m_{\mathbf{f}}(S) = \min_{\preceq} (\Lambda_S \cap
I_{\mathcal{C}}(\mathbf{f}))$, returning `none` when $\Lambda_S \cap I_{\mathcal{C}}(\mathbf{f})$
is empty. -/
noncomputable def restrictedMultiplicity {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (hS : S.FG) (m : MonomialOrder (Fin p)) (f : Fin p → ℕ) : Option (Fin p → ℕ) :=
  if hne : (restrictedMinGens C S hS f).Nonempty then
    some (exists_min_ordSyn m (S := (restrictedMinGens C S hS f : Set (Fin p → ℕ))) hne).choose
  else
    none

/-- Characterization of `restrictedMultiplicity C S hS m f = some x`. -/
lemma restrictedMultiplicity_eq_some_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {hS : S.FG} {m : MonomialOrder (Fin p)} {f x : Fin p → ℕ} :
    restrictedMultiplicity C S hS m f = some x ↔
      x ∈ restrictedMinGens C S hS f ∧
        ∀ y ∈ restrictedMinGens C S hS f, ordSyn m x ≤ ordSyn m y := by
  unfold restrictedMultiplicity
  split_ifs with hne
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact (exists_min_ordSyn m
        (S := (restrictedMinGens C S hS f : Set (Fin p → ℕ))) hne).choose_spec
    · rintro ⟨hx, hmin⟩
      have hspec := (exists_min_ordSyn m
        (S := (restrictedMinGens C S hS f : Set (Fin p → ℕ))) hne).choose_spec
      exact ordSyn_injective m (le_antisymm (hspec.2 x hx) (hmin _ hspec.1))
  · simp only [false_iff, not_and]
    intro hx
    exact (hne ⟨x, hx⟩).elim

/-- `restrictedMultiplicity C S hS m f = none` iff `restrictedMinGens C S hS f` is empty. -/
lemma restrictedMultiplicity_eq_none_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {hS : S.FG} {m : MonomialOrder (Fin p)} {f : Fin p → ℕ} :
    restrictedMultiplicity C S hS m f = none ↔ restrictedMinGens C S hS f = ∅ := by
  unfold restrictedMultiplicity
  split_ifs with hne
  · simp [hne.ne_empty]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-! ### Characterization of the root semigroup via $m_{\mathbf{f}}(S) \notin I_1(\mathbf{f})$ -/

/-- For `S ∈ irreducibleSet C m f` (with `f ∈ C`, `f ≠ 0`), `S` differs from `rootSemigroup`
if and only if `restrictedMultiplicity` exists and belongs to `iOneSet C m f`. -/
theorem exists_restrictedMultiplicity_mem_iOneSet_iff_ne_rootSemigroup {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (h : IsCSemigroup C S) (m : MonomialOrder (Fin p))
    {f : Fin p → ℕ} (hfC : f ∈ C) (hf0 : f ≠ 0) (hSirr : S ∈ irreducibleSet C m f) :
    (∃ x : Fin p → ℕ, restrictedMultiplicity C S h.fg m f = some x ∧ x ∈ iOneSet C m f) ↔
      S ≠ rootSemigroup C m f hf0 := by
  constructor
  · rintro ⟨x, hx_mult, hx1⟩ hroot
    subst hroot
    obtain ⟨hx_rm, _⟩ := restrictedMultiplicity_eq_some_iff.mp hx_mult
    obtain ⟨hx_min, _⟩ := mem_restrictedMinGens_iff.mp hx_rm
    have hxS : x ∈ rootSemigroup C m f hf0 := ((mem_minGens_iff h.fg).mp hx_min).1
    exact (mem_rootSemigroup_iff.mp hxS).2.2 hx1
  · intro hne_root
    have hf : IsFrobeniusVector C S m f := hSirr.2.1
    have hnot_sub : ¬ (gapSet C S ⊆ insert f (iOneSet C m f)) := fun hsub ↦
      hne_root (eq_rootSemigroup_of_gapSet_subset h hf hf0 hsub)
    obtain ⟨x, hx_gap, hx_not⟩ := Set.not_subset.mp hnot_sub
    rw [Set.mem_insert_iff, not_or] at hx_not
    obtain ⟨hxf, hx1⟩ := hx_not
    have hxC : x ∈ C := (mem_gapSet_iff.mp hx_gap).1
    have hx0 : x ≠ 0 := fun h0 ↦ (mem_gapSet_iff.mp hx_gap).2 (h0 ▸ zero_mem S)
    obtain ⟨g, hgPF, s, hsS, hxs⟩ := exists_pseudoFrobenius_add_eq_of_mem_gapSet h m hx_gap
    have hpf_cases := pseudoFrobeniusSet_eq_of_isIrreduciblePF hSirr.2.2 hf
    have hx_id : x ∈ idealCone C f := by
      rcases hpf_cases with hsym | ⟨half, h2half, hpsym⟩
      · have hgf : g = f := by
          rw [hsym, Set.mem_singleton_iff] at hgPF
          exact hgPF
        rw [hgf] at hxs
        exact mem_idealCone_iff.mpr ⟨hxC, relLe_iff.mpr ⟨s, h.le hsS, hxs⟩⟩
      · rw [hpsym, Set.mem_insert_iff, Set.mem_singleton_iff] at hgPF
        rcases hgPF with hgf | hgh
        · rw [hgf] at hxs
          exact mem_idealCone_iff.mpr ⟨hxC, relLe_iff.mpr ⟨s, h.le hsS, hxs⟩⟩
        · rw [hgh] at hxs
          have hhalfC : half ∈ C :=
            (h.cone.nsmul_mem_iff (by omega) half).mp (h2half ▸ hfC)
          refine mem_idealCone_iff.mpr
            ⟨hxC, relLe_iff.mpr ⟨s + half, add_mem (h.le hsS) hhalfC, ?_⟩⟩
          rw [← add_assoc, hxs, ← two_nsmul, h2half]
    have hx2 : x ∈ iTwoSet C m f := by
      rcases (Set.ext_iff.mp (iOneSet_union_iTwoSet C m f) x).mp ⟨hx_id, hx0⟩ with h1 | h2
      · exact (hx1 h1).elim
      · exact h2
    obtain ⟨_, z, hzC, hxz⟩ := mem_idealCone_iff.mp hx_id
    let y := natVecSub f x
    have hyC : y ∈ C := by
      dsimp [y]
      rw [natVecSub_eq_of_add_eq hxz]
      exact hzC
    have hxy : x + y = f := add_natVecSub_of_add_eq hxz
    have hy0 : y ≠ 0 := by
      intro hy0
      apply hxf
      rw [← hxy, hy0, add_zero]
    have h2y : 2 • ordSyn m y < ordSyn m f :=
      two_smul_lt_of_add_eq_of_lt m hxy (mem_iTwoSet_iff.mp hx2).2
    have hy1 : y ∈ iOneSet C m f :=
      mem_iOneSet_iff.mpr ⟨mem_idealCone_iff.mpr ⟨hyC, relLe_iff.mpr ⟨x, hxC, add_comm y x ▸ hxy⟩⟩,
        hy0, h2y.le⟩
    have hyS : y ∈ S := by
      by_contra hy_notS
      have hy_gap : y ∈ gapSet C S := mem_gapSet_iff.mpr ⟨hyC, hy_notS⟩
      obtain ⟨g', hg'PF, s', hs'S, hys'⟩ := exists_pseudoFrobenius_add_eq_of_mem_gapSet h m hy_gap
      rcases hpf_cases with hsym | ⟨half, h2half, hpsym⟩
      · have hg'f : g' = f := by
          rw [hsym, Set.mem_singleton_iff] at hg'PF
          exact hg'PF
        rw [hg'f] at hys'
        have hs'x : s' = x := add_left_cancel (a := y) (hys'.trans (add_comm x y ▸ hxy).symm)
        exact (mem_gapSet_iff.mp hx_gap).2 (hs'x ▸ hs'S)
      · rw [hpsym, Set.mem_insert_iff, Set.mem_singleton_iff] at hg'PF
        rcases hg'PF with hg'f | hg'h
        · rw [hg'f] at hys'
          have hs'x : s' = x := add_left_cancel (a := y) (hys'.trans (add_comm x y ▸ hxy).symm)
          exact (mem_gapSet_iff.mp hx_gap).2 (hs'x ▸ hs'S)
        · rw [hg'h] at hys'
          have hx_eq : x = half + s' := by
            ext i
            have hi1 := congr_fun hxy i
            have hi2 := congr_fun hys' i
            have hi3 := congr_fun h2half i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 hi3 ⊢
            omega
          by_cases hs'0 : s' = 0
          · subst hs'0
            rw [add_zero] at hx_eq
            apply hx1
            refine mem_iOneSet_iff.mpr ⟨hx_id, hx0, ?_⟩
            rw [hx_eq, ← map_nsmul, h2half]
          · have hhalf_pf : half ∈ pseudoFrobeniusSet C S := by
              rw [hpsym]
              exact Set.mem_insert_of_mem _ (Set.mem_singleton half)
            have hxS : x ∈ S := hx_eq ▸ (mem_pseudoFrobeniusSet_iff.mp hhalf_pf).2 s' hs'S hs'0
            exact (mem_gapSet_iff.mp hx_gap).2 hxS
    obtain ⟨w, hw_min, hwy⟩ := exists_minGen_relLe_of_mem h hyS hy0
    have hw_rm : w ∈ restrictedMinGens C S h.fg f :=
      mem_restrictedMinGens_iff.mpr
        ⟨hw_min, relLe_trans (fun _ hu _ hv ↦ add_mem hu hv) hwy
          (mem_idealCone_iff.mp (mem_iOneSet_iff.mp hy1).1).2⟩
    have hne : (restrictedMinGens C S h.fg f).Nonempty := ⟨w, hw_rm⟩
    let z0 := (exists_min_ordSyn m
      (S := (restrictedMinGens C S h.fg f : Set (Fin p → ℕ))) hne).choose
    have hz0_spec := (exists_min_ordSyn m
      (S := (restrictedMinGens C S h.fg f : Set (Fin p → ℕ))) hne).choose_spec
    have hz0_mult : restrictedMultiplicity C S h.fg m f = some z0 :=
      restrictedMultiplicity_eq_some_iff.mpr hz0_spec
    have hz0_id : z0 ∈ idealCone C f := mem_idealCone_of_mem_restrictedMinGens h hz0_spec.1
    have hz0_0 : z0 ≠ 0 :=
      ((mem_minGens_iff h.fg).mp (mem_restrictedMinGens_iff.mp hz0_spec.1).1).2.1
    have hz0_le_w : ordSyn m z0 ≤ ordSyn m w := hz0_spec.2 w hw_rm
    have hw_le_y : ordSyn m w ≤ ordSyn m y := ordSyn_monotone m (le_of_relLe hwy)
    have h2z0 : 2 • ordSyn m z0 ≤ ordSyn m f := by
      have h1 : 2 • ordSyn m z0 ≤ 2 • ordSyn m y := by
        rw [two_nsmul, two_nsmul]
        exact add_le_add (hz0_le_w.trans hw_le_y) (hz0_le_w.trans hw_le_y)
      exact h1.trans h2y.le
    exact ⟨z0, hz0_mult, mem_iOneSet_iff.mpr ⟨hz0_id, hz0_0, h2z0⟩⟩

/-! ### Directed tree $G_{\mathbf{f}} = (\mathfrak{I}(\mathbf{f}), E)$ (Theorem 12) -/

/-- Directed edge relation on `irreducibleSet C m f`: `(A, B) ∈ E` iff `A, B ∈ irreducibleSet C m f`
and `B = (A \ {m_f(A)}) ∪ {f - m_f(A)}` where `m_f(A) ∈ I_1(f)`. -/
def irreducibleTreeEdge {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p → ℕ) (A B : AddSubmonoid (Fin p → ℕ)) : Prop :=
  A ∈ irreducibleSet C m f ∧ B ∈ irreducibleSet C m f ∧
    ∃ (hA : IsCSemigroup C A) (x : Fin p → ℕ),
      restrictedMultiplicity C A hA.fg m f = some x ∧
      x ∈ iOneSet C m f ∧
      (B : Set (Fin p → ℕ)) = insert (natVecSub f x) ((A : Set (Fin p → ℕ)) \ {x})

/-- Every `x` with `2 • ordSyn m x < ordSyn m f` satisfies the three arithmetic side conditions
of Proposition 11 (`sonSemigroup_isIrreduciblePF`). -/
lemma son_side_conditions_of_two_smul_lt {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (m : MonomialOrder (Fin p)) {f x : Fin p → ℕ}
    (h2lt : 2 • ordSyn m x < ordSyn m f) :
    ¬ relLe S f (2 • x) ∧ 3 • x ≠ 2 • f ∧ 4 • x ≠ 3 • f := by
  refine ⟨?_, ?_, ?_⟩
  · intro hrel
    obtain ⟨s, _, hfs⟩ := relLe_iff.mp hrel
    have hle : ordSyn m f ≤ ordSyn m (2 • x) := by
      rw [← hfs, map_add]
      exact le_add_of_nonneg_right (zero_le_ordSyn m s)
    rw [map_nsmul] at hle
    exact not_lt_of_ge hle h2lt
  · intro h3
    have h6 : 6 • ordSyn m x = 4 • ordSyn m f := by
      calc
        6 • ordSyn m x = 2 • (3 • ordSyn m x) := by
          rw [show (6 : ℕ) = 3 * 2 by rfl, mul_nsmul]
        _ = 2 • ordSyn m (3 • x) := by rw [map_nsmul]
        _ = 2 • ordSyn m (2 • f) := by rw [h3]
        _ = 2 • (2 • ordSyn m f) := by rw [map_nsmul]
        _ = 4 • ordSyn m f := by
          rw [← mul_nsmul, show 2 * 2 = 4 by rfl]
    have h6lt : 6 • ordSyn m x < 3 • ordSyn m f := by
      calc
        6 • ordSyn m x = 3 • (2 • ordSyn m x) := by
          rw [show (6 : ℕ) = 2 * 3 by rfl, mul_nsmul]
        _ = 3 • ordSyn m (2 • x) := by rw [map_nsmul]
        _ < 3 • ordSyn m f :=
          nsmul_ordSyn_lt_nsmul m (k := 3) (by decide) (a := 2 • x) (b := f)
            (by rw [map_nsmul]; exact h2lt)
    have h3le4 : 3 • ordSyn m f ≤ 4 • ordSyn m f := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, add_nsmul, one_nsmul]
      exact le_add_of_nonneg_right (zero_le_ordSyn m f)
    exact not_lt_of_ge h3le4 (h6 ▸ h6lt)
  · intro h4
    have h4eq : 4 • ordSyn m x = 3 • ordSyn m f := by
      rw [← map_nsmul, h4, map_nsmul]
    have h4lt : 4 • ordSyn m x < 2 • ordSyn m f := by
      calc
        4 • ordSyn m x = 2 • (2 • ordSyn m x) := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul]
        _ = 2 • ordSyn m (2 • x) := by rw [map_nsmul]
        _ < 2 • ordSyn m f :=
          nsmul_ordSyn_lt_nsmul m (k := 2) (by decide) (a := 2 • x) (b := f)
            (by rw [map_nsmul]; exact h2lt)
    have h2le3 : 2 • ordSyn m f ≤ 3 • ordSyn m f := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul]
      exact le_add_of_nonneg_right (zero_le_ordSyn m f)
    exact not_lt_of_ge h2le3 (h4eq ▸ h4lt)

/-- Constructing the unique outgoing edge from any non-root vertex `A ∈ irreducibleSet C m f`. -/
lemma exists_irreducibleTreeEdge_of_ne_rootSemigroup {p : ℕ} {C A : AddSubmonoid (Fin p → ℕ)}
    (m : MonomialOrder (Fin p)) {f : Fin p → ℕ} (hfC : f ∈ C) (hf0 : f ≠ 0)
    (hA : A ∈ irreducibleSet C m f) (hne : A ≠ rootSemigroup C m f hf0) :
    ∃ B : AddSubmonoid (Fin p → ℕ), irreducibleTreeEdge C m f A B := by
  have hACS : IsCSemigroup C A := hA.1
  obtain ⟨x, hx_mult, hx1⟩ :=
    (exists_restrictedMultiplicity_mem_iOneSet_iff_ne_rootSemigroup hACS m hfC hf0 hA).mpr hne
  obtain ⟨hx_rm, _⟩ := restrictedMultiplicity_eq_some_iff.mp hx_mult
  obtain ⟨hx_min, hx_le⟩ := mem_restrictedMinGens_iff.mp hx_rm
  have h2le : 2 • ordSyn m x ≤ ordSyn m f := (mem_iOneSet_iff.mp hx1).2.2
  have h2lt : 2 • ordSyn m x < ordSyn m f := by
    refine h2le.lt_of_ne fun h2eq ↦ ?_
    have h2vec : 2 • x = f := by
      apply ordSyn_injective m
      rw [map_nsmul, h2eq]
    have hxA : x ∈ A := ((mem_minGens_iff hACS.fg).mp hx_min).1
    have hfA : f ∈ A := h2vec ▸ AddSubmonoid.nsmul_mem A hxA 2
    exact (mem_gapSet_iff.mp ((isFrobeniusVector_iff C A m f).mp hA.2.1).1).2 hfA
  obtain ⟨h2x, h3x, h4x⟩ := son_side_conditions_of_two_smul_lt (S := A) m h2lt
  let B := sonSemigroup C A hACS m hA.2.2 hA.2.1 x hx_min hx_le h2x h3x h4x
  refine ⟨B, hA, ⟨isCSemigroup_sonSemigroup hACS m hA.2.2 hA.2.1 hx_min hx_le h2x h3x h4x,
      isFrobeniusVector_sonSemigroup hACS m hA.2.2 hA.2.1 hx_min hx_le h2x h3x h4x,
      sonSemigroup_isIrreduciblePF hACS m hA.2.2 hA.2.1 hx_min hx_le h2x h3x h4x⟩,
    hACS, x, hx_mult, hx1, coe_sonSemigroup C A hACS m hA.2.2 hA.2.1 x hx_min hx_le h2x h3x h4x⟩

/-- Every vertex in `irreducibleSet C m f` has out-degree at most `1`. -/
lemma irreducibleTreeEdge_unique_target {p : ℕ} {C A B₁ B₂ : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (he₁ : irreducibleTreeEdge C m f A B₁) (he₂ : irreducibleTreeEdge C m f A B₂) :
    B₁ = B₂ := by
  obtain ⟨_, _, _, x₁, hx₁, _, hB₁⟩ := he₁
  obtain ⟨_, _, _, x₂, hx₂, _, hB₂⟩ := he₂
  have hx12 : x₁ = x₂ := Option.some.inj (hx₁.symm.trans hx₂)
  apply SetLike.ext
  intro z
  rw [← SetLike.mem_coe, hB₁, ← SetLike.mem_coe, hB₂, hx12]

/-- The root `rootSemigroup C m f hf0` has out-degree `0` (is a sink). -/
lemma not_irreducibleTreeEdge_rootSemigroup {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (m : MonomialOrder (Fin p)) {f : Fin p → ℕ} (hfC : f ∈ C)
    (hf0 : f ≠ 0) (B : AddSubmonoid (Fin p → ℕ)) :
    ¬ irreducibleTreeEdge C m f (rootSemigroup C m f hf0) B := by
  rintro ⟨hroot, _, hA, x, hx_mult, hx1, _⟩
  exact ((exists_restrictedMultiplicity_mem_iOneSet_iff_ne_rootSemigroup hA m hfC hf0 hroot).mp
    ⟨x, hx_mult, hx1⟩) rfl

/-- Number of elements of `A` lying in `I_1(f)`. -/
noncomputable def iOneCount {p : ℕ} (C A : AddSubmonoid (Fin p → ℕ))
    (m : MonomialOrder (Fin p)) (f : Fin p → ℕ) : ℕ := by
  classical
  exact ((iOneSetFinset C m f).filter fun z ↦ z ∈ A).card

/-- Along every directed edge `(A, B)`, the cardinality `|B ∩ I_1(f)|` drops by `1`. -/
lemma iOneCount_succ_of_irreducibleTreeEdge {p : ℕ} {C A B : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (he : irreducibleTreeEdge C m f A B) :
    iOneCount C B m f + 1 = iOneCount C A m f := by
  classical
  obtain ⟨hAirr, _, hA, x, hx_mult, hx1, hB⟩ := he
  obtain ⟨hx_rm, _⟩ := restrictedMultiplicity_eq_some_iff.mp hx_mult
  obtain ⟨hx_min, hx_le⟩ := mem_restrictedMinGens_iff.mp hx_rm
  have hxA : x ∈ A := ((mem_minGens_iff hA.fg).mp hx_min).1
  obtain ⟨_, _, hxz⟩ := relLe_iff.mp hx_le
  have hxr : x + natVecSub f x = f := add_natVecSub_of_add_eq hxz
  have h2le : 2 • ordSyn m x ≤ ordSyn m f := (mem_iOneSet_iff.mp hx1).2.2
  have h2lt : 2 • ordSyn m x < ordSyn m f := by
    refine h2le.lt_of_ne fun h2eq ↦ ?_
    have h2vec : 2 • x = f := ordSyn_injective m (by rw [map_nsmul, h2eq])
    have hfA : f ∈ A := h2vec ▸ AddSubmonoid.nsmul_mem A hxA 2
    exact (mem_gapSet_iff.mp ((isFrobeniusVector_iff C A m f).mp hAirr.2.1).1).2 hfA
  have hr_not_iOne : natVecSub f x ∉ iOneSet C m f := by
    intro hr1
    have hr2 := (mem_iOneSet_iff.mp hr1).2.2
    have hsum : 2 • ordSyn m x + 2 • ordSyn m (natVecSub f x) < 2 • ordSyn m f := by
      rw [two_nsmul (ordSyn m f)]
      exact add_lt_add_of_lt_of_le h2lt hr2
    have heq : 2 • ordSyn m x + 2 • ordSyn m (natVecSub f x) = 2 • ordSyn m f := by
      rw [← smul_add, ← map_add, hxr]
    exact hsum.ne heq
  have hfilt : ((iOneSetFinset C m f).filter fun z ↦ z ∈ B) =
      ((iOneSetFinset C m f).filter fun z ↦ z ∈ A).erase x := by
    ext z
    simp only [Finset.mem_filter, mem_iOneSetFinset_iff, Finset.mem_erase]
    rw [← SetLike.mem_coe, hB, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz1, rfl | ⟨hzA, hzx⟩⟩
      · exact (hr_not_iOne hz1).elim
      · exact ⟨hzx, hz1, hzA⟩
    · rintro ⟨hzx, hz1, hzA⟩
      exact ⟨hz1, Or.inr ⟨hzA, hzx⟩⟩
  have hx_mem : x ∈ (iOneSetFinset C m f).filter fun z ↦ z ∈ A := by
    simp [hx1, hxA]
  dsimp [iOneCount]
  rw [hfilt, Finset.card_erase_add_one hx_mem]

/-- **Theorem 12**: For every integer cone `C`, monomial order `m`, and
nonzero `f ∈ C`, the directed graph `(irreducibleSet C m f, irreducibleTreeEdge C m f)` is a
rooted tree with root `rootSemigroup C m f hf0`: every vertex `A ∈ irreducibleSet C m f` admits a
directed path to `rootSemigroup C m f hf0`, out-degrees are at most `1`, `rootSemigroup` is the
unique sink, and the graph has no directed cycles. -/
theorem irreducibleTree_rooted_at_rootSemigroup {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerCone C) (m : MonomialOrder (Fin p)) {f : Fin p → ℕ} (hfC : f ∈ C)
    (hf0 : f ≠ 0) :
    rootSemigroup C m f hf0 ∈ irreducibleSet C m f ∧
      (∀ B, ¬ irreducibleTreeEdge C m f (rootSemigroup C m f hf0) B) ∧
      (∀ A B₁ B₂, irreducibleTreeEdge C m f A B₁ → irreducibleTreeEdge C m f A B₂ → B₁ = B₂) ∧
      (∀ A, ¬ Relation.TransGen (irreducibleTreeEdge C m f) A A) ∧
      (∀ A ∈ irreducibleSet C m f,
        Relation.ReflTransGen (irreducibleTreeEdge C m f) A (rootSemigroup C m f hf0)) := by
  refine ⟨rootSemigroup_mem_irreducibleSet hC m hfC hf0,
    not_irreducibleTreeEdge_rootSemigroup m hfC hf0,
    fun _ _ _ h1 h2 ↦ irreducibleTreeEdge_unique_target h1 h2,
    fun A hcyc ↦ ?_,
    fun A hA ↦ ?_⟩
  · have hlt_of_trans : ∀ {X Y : AddSubmonoid (Fin p → ℕ)},
        Relation.TransGen (irreducibleTreeEdge C m f) X Y →
        iOneCount C Y m f < iOneCount C X m f := by
      intro X Y htr
      induction htr with
      | single he =>
        have h1 := iOneCount_succ_of_irreducibleTreeEdge he
        omega
      | tail _ he ih =>
        have h1 := iOneCount_succ_of_irreducibleTreeEdge he
        omega
    exact (hlt_of_trans hcyc).false
  · suffices hgen : ∀ k : ℕ, ∀ A ∈ irreducibleSet C m f, iOneCount C A m f = k →
        Relation.ReflTransGen (irreducibleTreeEdge C m f) A (rootSemigroup C m f hf0) from
      hgen (iOneCount C A m f) A hA rfl
    intro k
    induction k with
    | zero =>
      intro A hA hcnt
      by_cases hroot : A = rootSemigroup C m f hf0
      · rw [hroot]
      · exfalso
        obtain ⟨B, he⟩ := exists_irreducibleTreeEdge_of_ne_rootSemigroup m hfC hf0 hA hroot
        have h1 := iOneCount_succ_of_irreducibleTreeEdge he
        omega
    | succ n ih =>
      intro A hA hcnt
      by_cases hroot : A = rootSemigroup C m f hf0
      · rw [hroot]
      · obtain ⟨B, he⟩ := exists_irreducibleTreeEdge_of_ne_rootSemigroup m hfC hf0 hA hroot
        have h1 := iOneCount_succ_of_irreducibleTreeEdge he
        exact Relation.ReflTransGen.head he (ih B he.2.1 (by omega))

/-! ### Child enumeration in the rooted tree (Algorithm 1) -/

/-- Candidate minimal generators `x ∈ restrictedMinGens C A hA.fg f` of `A ∈ irreducibleSet C m f`
generating children `B = (A \ {x}) ∪ {f - x}` in the rooted tree (Algorithm 1). -/
noncomputable def irreducibleChildCandidates {p : ℕ} (C A : AddSubmonoid (Fin p → ℕ))
    (hA : IsCSemigroup C A) (m : MonomialOrder (Fin p)) (f : Fin p → ℕ) :
    Finset (Fin p → ℕ) := by
  classical
  exact (restrictedMinGens C A hA.fg f).filter fun x ↦
    x ∈ iTwoSet C m f ∧
      ¬ relLe A f (2 • x) ∧
      3 • x ≠ 2 • f ∧
      4 • x ≠ 3 • f ∧
      ∀ z ∈ restrictedMinGens C A hA.fg f, ordSyn m (natVecSub f x) ≤ ordSyn m z

/-- Membership in `irreducibleChildCandidates`. -/
lemma mem_irreducibleChildCandidates_iff {p : ℕ} {C A : AddSubmonoid (Fin p → ℕ)}
    {hA : IsCSemigroup C A} {m : MonomialOrder (Fin p)} {f x : Fin p → ℕ} :
    x ∈ irreducibleChildCandidates C A hA m f ↔
      x ∈ minGens A hA.fg ∧
      relLe C x f ∧
      x ∈ iTwoSet C m f ∧
      ¬ relLe A f (2 • x) ∧
      3 • x ≠ 2 • f ∧
      4 • x ≠ 3 • f ∧
      ∀ z ∈ restrictedMinGens C A hA.fg f, ordSyn m (natVecSub f x) ≤ ordSyn m z := by
  classical
  simp [irreducibleChildCandidates, and_assoc]

/-- The finite set of children of `A` computed by Algorithm 1. -/
noncomputable def irreducibleChildren {p : ℕ} (C A : AddSubmonoid (Fin p → ℕ))
    (hA : IsCSemigroup C A) (m : MonomialOrder (Fin p)) (f : Fin p → ℕ) :
    Finset (AddSubmonoid (Fin p → ℕ)) := by
  classical
  exact (irreducibleChildCandidates C A hA m f).image fun x ↦
    AddSubmonoid.closure (insert (natVecSub f x) ((A : Set (Fin p → ℕ)) \ {x}))

/-- **Algorithm 1 Soundness**: every semigroup produced by `irreducibleChildren` is a child `B`
of `A` in `irreducibleTreeEdge C m f`. -/
theorem irreducibleChildren_sound {p : ℕ} {C A B : AddSubmonoid (Fin p → ℕ)}
    {hA : IsCSemigroup C A} {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hAirr : A ∈ irreducibleSet C m f)
    (hBmem : B ∈ irreducibleChildren C A hA m f) :
    irreducibleTreeEdge C m f B A := by
  classical
  rw [irreducibleChildren, Finset.mem_image] at hBmem
  obtain ⟨x, hx_cand, rfl⟩ := hBmem
  obtain ⟨hx_min, hx_le, hx2, h2x, h3x_2f, h4x_3f, hmin_prop⟩ :=
    mem_irreducibleChildCandidates_iff.mp hx_cand
  obtain ⟨z, hzC, hxz⟩ := relLe_iff.mp hx_le
  let y := natVecSub f x
  have hyC : y ∈ C := by
    dsimp [y]
    rw [natVecSub_eq_of_add_eq hxz]
    exact hzC
  have hxy : x + y = f := add_natVecSub_of_add_eq hxz
  have hxA : x ∈ A := ((mem_minGens_iff hA.fg).mp hx_min).1
  have hf_gapA : f ∈ gapSet C A := ((isFrobeniusVector_iff C A m f).mp hAirr.2.1).1
  have hy_notA : y ∉ A := fun hyA ↦ (mem_gapSet_iff.mp hf_gapA).2 (hxy ▸ add_mem hxA hyA)
  let S' := sonSemigroup C A hA m hAirr.2.2 hAirr.2.1 x hx_min hx_le h2x h3x_2f h4x_3f
  have hS'CS : IsCSemigroup C S' :=
    isCSemigroup_sonSemigroup hA m hAirr.2.2 hAirr.2.1 hx_min hx_le h2x h3x_2f h4x_3f
  have hS'irr : S' ∈ irreducibleSet C m f :=
    ⟨hS'CS, isFrobeniusVector_sonSemigroup hA m hAirr.2.2 hAirr.2.1 hx_min hx_le h2x h3x_2f h4x_3f,
      sonSemigroup_isIrreduciblePF hA m hAirr.2.2 hAirr.2.1 hx_min hx_le h2x h3x_2f h4x_3f⟩
  have hcl_eq : AddSubmonoid.closure (insert y ((A : Set (Fin p → ℕ)) \ {x})) = S' := by
    have hset : insert y ((A : Set (Fin p → ℕ)) \ {x}) = (S' : Set (Fin p → ℕ)) :=
      (coe_sonSemigroup C A hA m hAirr.2.2 hAirr.2.1 x hx_min hx_le h2x h3x_2f h4x_3f).symm
    rw [hset]
    exact AddSubmonoid.closure_eq S'
  rw [hcl_eq]
  have hy0 : y ≠ 0 := by
    intro hy0
    apply (mem_gapSet_iff.mp hf_gapA).2
    have heq : x = f := by
      ext i
      have hi1 := congr_fun hxy i
      have hi2 : y i = 0 := congr_fun hy0 i
      simp only [Pi.add_apply] at hi1
      omega
    exact heq ▸ hxA
  have h2y : 2 • ordSyn m y < ordSyn m f :=
    two_smul_lt_of_add_eq_of_lt m hxy (mem_iTwoSet_iff.mp hx2).2
  have hy1 : y ∈ iOneSet C m f :=
    mem_iOneSet_iff.mpr ⟨mem_idealCone_iff.mpr ⟨hyC, relLe_iff.mpr ⟨x, hA.le hxA,
      add_comm y x ▸ hxy⟩⟩, hy0, h2y.le⟩
  have hyS' : y ∈ S' := by
    change y ∈ (S' : Set (Fin p → ℕ))
    rw [coe_sonSemigroup]
    exact Set.mem_insert y _
  have hy_minS' : y ∈ minGens S' hS'CS.fg := by
    refine (mem_minGens_iff hS'CS.fg).mpr ⟨hyS', hy0, fun a ha b hb hab ↦ ?_⟩
    change a ∈ (S' : Set (Fin p → ℕ)) at ha
    change b ∈ (S' : Set (Fin p → ℕ)) at hb
    rw [coe_sonSemigroup, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | ⟨haA, _⟩ <;> rcases hb with rfl | ⟨hbA, _⟩
    · exfalso
      apply hy0
      ext i
      have hi : y i + y i = y i := congr_fun hab i
      simp only [Pi.zero_apply]
      omega
    · by_cases hb0 : b = 0
      · exact Or.inr hb0
      · exfalso
        have hy_eq : y = y + b := hab.symm
        apply hb0
        exact add_left_cancel (a := y) (hy_eq.symm.trans (add_zero y).symm)
    · by_cases ha0 : a = 0
      · exact Or.inl ha0
      · exfalso
        have hy_eq : y = a + y := hab.symm
        apply ha0
        exact add_right_cancel (b := y) (hy_eq.symm.trans (zero_add y).symm)
    · exact (hy_notA (hab ▸ add_mem haA hbA)).elim
  have hy_rmS' : y ∈ restrictedMinGens C S' hS'CS.fg f :=
    mem_restrictedMinGens_iff.mpr ⟨hy_minS', relLe_iff.mpr ⟨x, hA.le hxA, add_comm y x ▸ hxy⟩⟩
  have hy_multS' : restrictedMultiplicity C S' hS'CS.fg m f = some y := by
    refine restrictedMultiplicity_eq_some_iff.mpr ⟨hy_rmS', fun w hw ↦ ?_⟩
    obtain ⟨hw_min, hw_le⟩ := mem_restrictedMinGens_iff.mp hw
    have hwS' : w ∈ S' := ((mem_minGens_iff hS'CS.fg).mp hw_min).1
    have hw0 : w ≠ 0 := ((mem_minGens_iff hS'CS.fg).mp hw_min).2.1
    change w ∈ (S' : Set (Fin p → ℕ)) at hwS'
    rw [coe_sonSemigroup, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hwS'
    rcases hwS' with rfl | ⟨hwA, _⟩
    · exact le_rfl
    · obtain ⟨u, hu_min, hu_le_w⟩ := exists_minGen_relLe_of_mem hA hwA hw0
      have hu_rm : u ∈ restrictedMinGens C A hA.fg f :=
        mem_restrictedMinGens_iff.mpr
          ⟨hu_min, relLe_trans (fun _ hu _ hv ↦ add_mem hu hv) hu_le_w hw_le⟩
      exact (hmin_prop u hu_rm).trans (ordSyn_monotone m (le_of_relLe hu_le_w))
  refine ⟨hS'irr, hAirr, hS'CS, y, hy_multS', hy1, ?_⟩
  ext w
  rw [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    coe_sonSemigroup, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  have hry : natVecSub f y = x := natVecSub_eq_of_add_eq (add_comm y x ▸ hxy)
  rw [hry]
  constructor
  · intro hwA
    by_cases hwx : w = x
    · exact Or.inl hwx
    · exact Or.inr ⟨Or.inr ⟨hwA, hwx⟩, fun hwy ↦ hy_notA (hwy ▸ hwA)⟩
  · rintro (rfl | ⟨rfl | ⟨hwA, _⟩, hwy⟩)
    · exact hxA
    · exact (hwy rfl).elim
    · exact hwA

/-- **Algorithm 1 Completeness**: every child `B` of `A` in `irreducibleTreeEdge C m f` is
produced by `irreducibleChildren`. -/
theorem irreducibleChildren_complete {p : ℕ} {C A B : AddSubmonoid (Fin p → ℕ)}
    (hA : IsCSemigroup C A) {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (he : irreducibleTreeEdge C m f B A) :
    B ∈ irreducibleChildren C A hA m f := by
  classical
  obtain ⟨hBirr, hAirr, hBCS, y, hy_mult, hy1, hA_eq⟩ := he
  obtain ⟨hy_rm, hy_min_prop⟩ := restrictedMultiplicity_eq_some_iff.mp hy_mult
  obtain ⟨hy_min, hy_le⟩ := mem_restrictedMinGens_iff.mp hy_rm
  obtain ⟨z, hzC, hyz⟩ := relLe_iff.mp hy_le
  let x := natVecSub f y
  have hxC : x ∈ C := by
    dsimp [x]
    rw [natVecSub_eq_of_add_eq hyz]
    exact hzC
  have hyx : y + x = f := add_natVecSub_of_add_eq hyz
  have hxy : x + y = f := add_comm y x ▸ hyx
  have hyB : y ∈ B := ((mem_minGens_iff hBCS.fg).mp hy_min).1
  have hf_gapA : f ∈ gapSet C A := ((isFrobeniusVector_iff C A m f).mp hAirr.2.1).1
  have hf_gapB : f ∈ gapSet C B := ((isFrobeniusVector_iff C B m f).mp hBirr.2.1).1
  have hx_notB : x ∉ B := fun hxB ↦ (mem_gapSet_iff.mp hf_gapB).2 (hyx ▸ add_mem hyB hxB)
  have hxy_ne : x ≠ y := fun heq ↦ hx_notB (heq ▸ hyB)
  have hxA : x ∈ A := by
    rw [← SetLike.mem_coe, hA_eq]
    exact Set.mem_insert x _
  have hy_notA : y ∉ A := by
    rw [← SetLike.mem_coe, hA_eq, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    rintro (hyx' | ⟨_, hyy⟩)
    · exact hxy_ne hyx'.symm
    · exact hyy rfl
  have hx0 : x ≠ 0 := by
    intro hx0
    apply (mem_gapSet_iff.mp hf_gapB).2
    have heq : y = f := by
      ext i
      have hi1 := congr_fun hyx i
      have hi2 : x i = 0 := congr_fun hx0 i
      simp only [Pi.add_apply] at hi1
      omega
    exact heq ▸ hyB
  have h2y : 2 • ordSyn m y ≤ ordSyn m f := (mem_iOneSet_iff.mp hy1).2.2
  have h2y_lt : 2 • ordSyn m y < ordSyn m f := by
    refine h2y.lt_of_ne fun h2eq ↦ ?_
    have h2vec : 2 • y = f := ordSyn_injective m (by rw [map_nsmul, h2eq])
    have hfB : f ∈ B := h2vec ▸ AddSubmonoid.nsmul_mem B hyB 2
    exact (mem_gapSet_iff.mp hf_gapB).2 hfB
  have h2x_gt : ordSyn m f < 2 • ordSyn m x := by
    by_contra! hle
    have hsum : 2 • ordSyn m y + 2 • ordSyn m x < 2 • ordSyn m f := by
      rw [two_nsmul (ordSyn m f)]
      exact add_lt_add_of_lt_of_le h2y_lt hle
    have heq : 2 • ordSyn m y + 2 • ordSyn m x = 2 • ordSyn m f := by
      rw [← smul_add, ← map_add, hyx]
    exact hsum.ne heq
  have hx_minA : x ∈ minGens A hA.fg := by
    refine (mem_minGens_iff hA.fg).mpr ⟨hxA, hx0, fun a ha b hb hab ↦ ?_⟩
    rw [← SetLike.mem_coe, hA_eq, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | ⟨haB, _⟩ <;> rcases hb with rfl | ⟨hbB, _⟩
    · exfalso
      apply hx0
      ext i
      have hi : x i + x i = x i := congr_fun hab i
      simp only [Pi.zero_apply]
      omega
    · by_cases hb0 : b = 0
      · exact Or.inr hb0
      · exfalso
        have hx_eq : x = x + b := hab.symm
        apply hb0
        exact add_left_cancel (a := x) (hx_eq.symm.trans (add_zero x).symm)
    · by_cases ha0 : a = 0
      · exact Or.inl ha0
      · exfalso
        have hx_eq : x = a + x := hab.symm
        apply ha0
        exact add_right_cancel (b := x) (hx_eq.symm.trans (zero_add x).symm)
    · exact (hx_notB (hab ▸ add_mem haB hbB)).elim
  have h2x_notA : ¬ relLe A f (2 • x) := by
    intro hrel
    obtain ⟨s, hsA, hfs⟩ := relLe_iff.mp hrel
    have hsx : s ≠ x := by
      intro hsx
      subst hsx
      apply (mem_gapSet_iff.mp hf_gapA).2
      have hfx : f = x := by
        ext i
        have hi := congr_fun hfs i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
        omega
      exact hfx ▸ hxA
    have hsB : s ∈ B := by
      rw [hA_eq, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hsA
      rcases hsA with rfl | ⟨hsB, _⟩
      · exact (hsx rfl).elim
      · exact hsB
    have hyxs : y + s = x := by
      ext i
      have hi1 := congr_fun hyx i
      have hi2 := congr_fun hfs i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
      omega
    exact hx_notB (hyxs ▸ add_mem hyB hsB)
  have h3x_2f : 3 • x ≠ 2 • f := by
    intro h3
    apply hx_notB
    have hx_eq : 2 • y = x := by
      ext i
      have hi1 := congr_fun h3 i
      have hi2 : x i + y i = f i := congr_fun hxy i
      dsimp [x] at hi1 hi2 ⊢
      omega
    exact hx_eq ▸ AddSubmonoid.nsmul_mem B hyB 2
  have h4x_3f : 4 • x ≠ 3 • f := by
    intro h4
    apply hx_notB
    have hx_eq : 3 • y = x := by
      ext i
      have hi1 := congr_fun h4 i
      have hi2 : x i + y i = f i := congr_fun hxy i
      dsimp [x] at hi1 hi2 ⊢
      omega
    exact hx_eq ▸ AddSubmonoid.nsmul_mem B hyB 3
  have hrx_eq_y : natVecSub f x = y := natVecSub_eq_of_add_eq hxy
  have hx_cand : x ∈ irreducibleChildCandidates C A hA m f := by
    refine mem_irreducibleChildCandidates_iff.mpr ⟨hx_minA, relLe_iff.mpr ⟨y, hBCS.le hyB, hxy⟩,
      mem_iTwoSet_iff.mpr ⟨mem_idealCone_iff.mpr ⟨hxC, relLe_iff.mpr ⟨y, hBCS.le hyB, hxy⟩⟩,
        h2x_gt⟩, h2x_notA, h3x_2f, h4x_3f, fun w hw ↦ ?_⟩
    rw [hrx_eq_y]
    obtain ⟨hw_min, hw_le⟩ := mem_restrictedMinGens_iff.mp hw
    have hwA : w ∈ A := ((mem_minGens_iff hA.fg).mp hw_min).1
    have hw0 : w ≠ 0 := ((mem_minGens_iff hA.fg).mp hw_min).2.1
    rw [← SetLike.mem_coe, hA_eq, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hwA
    rcases hwA with rfl | ⟨hwB, _⟩
    · have hlt_xy : ordSyn m y < ordSyn m x := by
        by_contra! hle_yx
        have hsum : 2 • ordSyn m x ≤ 2 • ordSyn m y := by
          rw [two_nsmul, two_nsmul]
          exact add_le_add hle_yx hle_yx
        exact not_lt_of_ge hsum (h2y_lt.trans h2x_gt)
      exact hlt_xy.le
    · obtain ⟨u, hu_min, hu_le_w⟩ := exists_minGen_relLe_of_mem hBCS hwB hw0
      have hu_rm : u ∈ restrictedMinGens C B hBCS.fg f :=
        mem_restrictedMinGens_iff.mpr
          ⟨hu_min, relLe_trans (fun _ hu _ hv ↦ add_mem hu hv) hu_le_w hw_le⟩
      exact (hy_min_prop u hu_rm).trans (ordSyn_monotone m (le_of_relLe hu_le_w))
  rw [irreducibleChildren, Finset.mem_image]
  refine ⟨x, hx_cand, ?_⟩
  have hset : insert (natVecSub f x) ((A : Set (Fin p → ℕ)) \ {x}) = (B : Set (Fin p → ℕ)) := by
    rw [hrx_eq_y]
    ext w
    rw [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, hA_eq,
      Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨rfl | ⟨hwB, _⟩, hwx⟩)
      · exact hyB
      · exact (hwx rfl).elim
      · exact hwB
    · intro hwB
      by_cases hwy : w = y
      · exact Or.inl hwy
      · exact Or.inr ⟨Or.inr ⟨hwB, hwy⟩, fun hwx ↦ hx_notB (hwx ▸ hwB)⟩
  rw [hset]
  exact AddSubmonoid.closure_eq B

end

end Papers.arxiv_2305_05044
