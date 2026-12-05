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

public import Papers.arxiv_2305_05044.Defs
public import Papers.arxiv_2305_05044.Orders

/-!
# Trees of Irreducible $\mathcal{C}$-Semigroups

This module formalizes Section 3 ("Trees of irreducible $\mathcal{C}$-semigroups") of
García-García, Marín-Aragón, Sánchez-Loureiro, and Vigneron-Tenorio (*Some properties of affine
$\mathcal{C}$-semigroups*, `arXiv:2305.05044`, lines 275–388): the cone interval
$I_{\mathcal{C}}(\mathbf{f}) = I_1(\mathbf{f}) \sqcup I_2(\mathbf{f})$, the root semigroup
$S(\mathbf{f})$, the son construction $S' = (S \setminus \{\mathbf{x}\}) \cup \{\mathbf{f} -
\mathbf{x}\}$, the rooted tree structure on irreducible $\mathcal{C}$-semigroups with fixed
Frobenius vector $\mathbf{f}$, and the child-enumeration algorithm.

## Main declarations

- `idealCone`, `idealConeFinset`, `iOneSet`, `iOneSetFinset`, `iTwoSet`, `iTwoSetFinset`:
  cone interval $I_{\mathcal{C}}(\mathbf{f})$ and its disjoint partition
  $I_1(\mathbf{f}) \sqcup I_2(\mathbf{f})$.
- `rootSemigroup`, `isCSemigroup_rootSemigroup`, `isFrobeniusVector_rootSemigroup`,
  `IsIrreduciblePF`, `rootSemigroup_isIrreduciblePF`, `eq_rootSemigroup_of_gapSet_subset`:
  construction and uniqueness of the root irreducible $\mathcal{C}$-semigroup $S(\mathbf{f})$.
- `sonSemigroup`, `isCSemigroup_sonSemigroup`, `gapSet_sonSemigroup`,
  `isFrobeniusVector_sonSemigroup`, `sonSemigroup_isIrreduciblePF`: son construction preserving
  irreducibility and Frobenius vector.
- `irreducibleSet`, `restrictedMinGen`, `restrictedMinGen_nonempty_iff_ne_rootSemigroup`,
  `irreducibleTreeEdge`, `irreducibleTree_rooted_at_rootSemigroup`: the rooted tree of
  irreducible $\mathcal{C}$-semigroups with Frobenius vector $\mathbf{f}$.
- `irreducibleChildCandidates`, `irreducibleChildren`, `irreducibleChildren_sound`,
  `irreducibleChildren_complete`: sound and complete child enumeration for the tree algorithm.

## Source correspondence

Formalizes `fundamental_gaps.tex` lines 275–388, including
`\label{son}` and `\label{a:treeIrreducible}`.

## Formalization Notes

Includes the repaired uniqueness hypothesis `IsFrobeniusVector C T m' f` in
`eq_rootSemigroup_of_gapSet_subset`, the restricted multiplicity `restrictedMinGen` on
`minGens A hA.fg ∩ iOneSetFinset C m f` in `irreducibleTreeEdge`, and the corrected conditions
`3 • x ≠ 2 • f` and `ordSyn m (natVecSub f x) < ordSyn m y` for minimal generators `y ∈ I_1(f)`
in `irreducibleChildCandidates` / `irreducibleChildren`.
-/

namespace Papers.arxiv_2305_05044

private lemma ordSyn_add_lt_add_left {p : ℕ} (m : MonomialOrder (Fin p)) (a : Fin p → ℕ)
    {b c : Fin p → ℕ} (h : ordSyn m b < ordSyn m c) :
    ordSyn m (a + b) < ordSyn m (a + c) := by
  rw [map_add, map_add]
  refine (add_le_add_right h.le (ordSyn m a)).lt_of_ne fun heq ↦ ?_
  have h1 : ordSyn m (a + b) = ordSyn m (a + c) := by simpa [map_add] using heq
  exact h.ne (congrArg (ordSyn m) (add_left_cancel (ordSyn_injective m h1)))

private lemma ordSyn_lt_add_of_lt_of_le {p : ℕ} (m : MonomialOrder (Fin p))
    {a b c d : Fin p → ℕ} (hab : ordSyn m a < ordSyn m b) (hcd : ordSyn m c ≤ ordSyn m d) :
    ordSyn m (a + c) < ordSyn m (b + d) := by
  rw [map_add, map_add]
  have h1 : ordSyn m a + ordSyn m c < ordSyn m b + ordSyn m c := by
    simpa [add_comm] using ordSyn_add_lt_add_left m c hab
  exact lt_of_lt_of_le h1 (add_le_add_right hcd (ordSyn m b))

private lemma nsmul_ordSyn_lt_nsmul_iff {p : ℕ} (m : MonomialOrder (Fin p)) {k : ℕ}
    (hk : 0 < k) (a b : Fin p → ℕ) :
    k • ordSyn m a < k • ordSyn m b ↔ ordSyn m a < ordSyn m b := by
  constructor
  · intro hlt
    by_contra! hle
    have hle' : k • ordSyn m b ≤ k • ordSyn m a := by
      clear hlt
      induction k with
      | zero => omega
      | succ n ih =>
        rcases eq_or_ne n 0 with rfl | hn0
        · simpa using hle
        · rw [succ_nsmul, succ_nsmul]
          exact add_le_add (ih (Nat.pos_of_ne_zero hn0)) hle
    exact not_lt_of_ge hle' hlt
  · intro hlt
    have hle : k • ordSyn m a ≤ k • ordSyn m b := by
      induction k with
      | zero => omega
      | succ n ih =>
        rcases eq_or_ne n 0 with rfl | hn0
        · simpa using hlt.le
        · rw [succ_nsmul, succ_nsmul]
          exact add_le_add (ih (Nat.pos_of_ne_zero hn0)) hlt.le
    refine hle.lt_of_ne fun heq ↦ hlt.ne ?_
    rw [← map_nsmul, ← map_nsmul] at heq
    have hvec : k • a = k • b := ordSyn_injective m heq
    have hab : a = b := by
      ext i
      have hi : k * a i = k * b i := by simpa using congr_fun hvec i
      exact Nat.eq_of_mul_eq_mul_left hk hi
    rw [hab]

private lemma two_smul_ordSyn_eq_of_add_eq {p : ℕ} (m : MonomialOrder (Fin p))
    {a b f : Fin p → ℕ} (hab : a + b = f)
    (ha : 2 • ordSyn m a ≤ ordSyn m f) (hb : 2 • ordSyn m b ≤ ordSyn m f) :
    a = b := by
  have hsum : 2 • ordSyn m a + 2 • ordSyn m b = ordSyn m f + ordSyn m f := by
    rw [← map_nsmul, ← map_nsmul, ← map_add, ← nsmul_add, hab, two_nsmul, map_add]
  have ha_eq : 2 • ordSyn m a = ordSyn m f := by
    refine le_antisymm ha (not_lt.mp fun hlt ↦ ?_)
    have hlt' : 2 • ordSyn m a + 2 • ordSyn m b < ordSyn m f + ordSyn m f := by
      rw [← map_nsmul, ← map_nsmul, ← map_add, ← map_add]
      rw [← map_nsmul] at hlt hb
      exact ordSyn_lt_add_of_lt_of_le m hlt hb
    exact hlt'.ne hsum
  have hb_eq : 2 • ordSyn m b = ordSyn m f := by
    refine le_antisymm hb (not_lt.mp fun hlt ↦ ?_)
    have hlt' : 2 • ordSyn m a + 2 • ordSyn m b < ordSyn m f + ordSyn m f := by
      rw [← map_nsmul, ← map_nsmul, ← map_add, ← map_add]
      rw [← map_nsmul] at hlt ha
      rw [add_comm (2 • a), add_comm f]
      exact ordSyn_lt_add_of_lt_of_le m hlt ha
    exact hlt'.ne hsum
  have h2ab : 2 • a = 2 • b := by
    apply ordSyn_injective m
    rw [map_nsmul, map_nsmul, ha_eq, hb_eq]
  ext i
  have hi : 2 * a i = 2 * b i := by simpa using congr_fun h2ab i
  omega

private lemma exists_minGen_add_eq_of_ne_zero {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (hS : S.FG) {t : Fin p → ℕ} (htS : t ∈ S) (ht0 : t ≠ 0) :
    ∃ x ∈ minGens S hS, ∃ r ∈ S, x + r = t := by
  have hcl : t ∈ AddSubmonoid.closure (minGens S hS : Set (Fin p → ℕ)) := by
    simpa [closure_minGens hS] using htS
  refine AddSubmonoid.closure_induction
    (motive := fun z _ ↦ z ≠ 0 → ∃ x ∈ minGens S hS, ∃ r ∈ S, x + r = z)
    (fun x hx _ ↦ ⟨x, Finset.mem_coe.mp hx, 0, zero_mem S, add_zero x⟩)
    (fun h0 ↦ (h0 rfl).elim) (fun a b ha hb iha ihb hab0 ↦ ?_) hcl ht0
  by_cases ha0 : a = 0
  · subst ha0
    rw [zero_add] at hab0 ⊢
    exact ihb hab0
  · obtain ⟨x, hx, r, hrS, har⟩ := iha ha0
    have hbS : b ∈ S := by
      rw [← closure_minGens hS]
      exact hb
    refine ⟨x, hx, r + b, add_mem hrS hbS, ?_⟩
    rw [← add_assoc, har]

private lemma frobeniusVector_mem_pseudoFrobeniusSet {p : ℕ} {C T : AddSubmonoid (Fin p → ℕ)}
    (hT : IsCSemigroup C T) {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hf : IsFrobeniusVector C T m f) :
    f ∈ pseudoFrobeniusSet C T := by
  obtain ⟨hf_gap, hf_max⟩ := (isFrobeniusVector_iff C T m f).mp hf
  refine mem_pseudoFrobeniusSet_iff.mpr ⟨hf_gap, fun s hs hs0 ↦ ?_⟩
  by_contra hnotT
  have hC : f + s ∈ C := add_mem (mem_gapSet_iff.mp hf_gap).1 (hT.le hs)
  have hle : ordSyn m (f + s) ≤ ordSyn m f := hf_max (f + s) (mem_gapSet_iff.mpr ⟨hC, hnotT⟩)
  have hlt : ordSyn m f < ordSyn m (f + s) := by
    rw [map_add]
    exact lt_add_of_pos_right (ordSyn m f) ((zero_lt_ordSyn_iff m s).mpr hs0)
  exact not_lt_of_ge hle hlt

@[expose] public section

/-! ### Cone intervals $I_{\mathcal{C}}(\mathbf{f}) = I_1(\mathbf{f}) \sqcup I_2(\mathbf{f})$ -/

/-- The cone interval $I_{\mathcal{C}}(\mathbf{f}) = \{\mathbf{x} \in \mathcal{C} \mid
\mathbf{x} \le_{\mathcal{C}} \mathbf{f}\}$. -/
def idealCone {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (f : Fin p → ℕ) : Set (Fin p → ℕ) :=
  {x ∈ C | relLe C x f}

/-- Membership in `idealCone C f`. -/
lemma mem_idealCone_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} {f x : Fin p → ℕ} :
    x ∈ idealCone C f ↔ x ∈ C ∧ relLe C x f :=
  Iff.rfl

/-- `idealCone C f` is finite for every ambient submonoid `C` and vector `f`. -/
lemma idealCone_finite {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (f : Fin p → ℕ) :
    (idealCone C f).Finite := by
  let box : Finset (Fin p → ℕ) := Fintype.piFinset fun i : Fin p ↦ Finset.range (f i + 1)
  refine box.finite_toSet.subset fun x hx ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact le_of_relLe ((mem_idealCone_iff.mp hx).2) i

/-- The finite set $I_{\mathcal{C}}(\mathbf{f})$. -/
noncomputable def idealConeFinset {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (f : Fin p → ℕ) :
    Finset (Fin p → ℕ) :=
  (idealCone_finite C f).toFinset

/-- Membership in `idealConeFinset C f`. -/
@[simp]
lemma mem_idealConeFinset_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} {f x : Fin p → ℕ} :
    x ∈ idealConeFinset C f ↔ x ∈ idealCone C f :=
  (idealCone_finite C f).mem_toFinset

/-- Coercion of `idealConeFinset C f` to a set equals `idealCone C f`. -/
@[simp]
lemma coe_idealConeFinset {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (f : Fin p → ℕ) :
    (idealConeFinset C f : Set (Fin p → ℕ)) = idealCone C f :=
  (idealCone_finite C f).coe_toFinset

/-- The lower half $I_1(\mathbf{f}) = \{\mathbf{x} \in I_{\mathcal{C}}(\mathbf{f}) \mid
\mathbf{x} \neq 0,\; 2\mathbf{x} \preceq \mathbf{f}\}$. -/
def iOneSet {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p → ℕ) : Set (Fin p → ℕ) :=
  {x ∈ idealCone C f | x ≠ 0 ∧ 2 • ordSyn m x ≤ ordSyn m f}

/-- Membership in `iOneSet C m f`. -/
lemma mem_iOneSet_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} {m : MonomialOrder (Fin p)}
    {f x : Fin p → ℕ} :
    x ∈ iOneSet C m f ↔ x ∈ idealCone C f ∧ x ≠ 0 ∧ 2 • ordSyn m x ≤ ordSyn m f :=
  Iff.rfl

/-- `iOneSet C m f` is finite. -/
lemma iOneSet_finite {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p → ℕ) : (iOneSet C m f).Finite :=
  (idealCone_finite C f).subset fun _ hx ↦ (mem_iOneSet_iff.mp hx).1

/-- The finite set $I_1(\mathbf{f})$. -/
noncomputable def iOneSetFinset {p : ℕ} (C : AddSubmonoid (Fin p → ℕ))
    (m : MonomialOrder (Fin p)) (f : Fin p → ℕ) : Finset (Fin p → ℕ) :=
  (iOneSet_finite C m f).toFinset

/-- Membership in `iOneSetFinset C m f`. -/
@[simp]
lemma mem_iOneSetFinset_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} {f x : Fin p → ℕ} :
    x ∈ iOneSetFinset C m f ↔ x ∈ iOneSet C m f :=
  (iOneSet_finite C m f).mem_toFinset

/-- Coercion of `iOneSetFinset C m f` to a set equals `iOneSet C m f`. -/
@[simp]
lemma coe_iOneSetFinset {p : ℕ} (C : AddSubmonoid (Fin p → ℕ))
    (m : MonomialOrder (Fin p)) (f : Fin p → ℕ) :
    (iOneSetFinset C m f : Set (Fin p → ℕ)) = iOneSet C m f :=
  (iOneSet_finite C m f).coe_toFinset

/-- The upper half $I_2(\mathbf{f}) = \{\mathbf{x} \in I_{\mathcal{C}}(\mathbf{f}) \mid
\mathbf{f} \prec 2\mathbf{x}\}$. -/
def iTwoSet {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p → ℕ) : Set (Fin p → ℕ) :=
  {x ∈ idealCone C f | ordSyn m f < 2 • ordSyn m x}

/-- Membership in `iTwoSet C m f`. -/
lemma mem_iTwoSet_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} {m : MonomialOrder (Fin p)}
    {f x : Fin p → ℕ} :
    x ∈ iTwoSet C m f ↔ x ∈ idealCone C f ∧ ordSyn m f < 2 • ordSyn m x :=
  Iff.rfl

/-- `iTwoSet C m f` is finite. -/
lemma iTwoSet_finite {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p → ℕ) : (iTwoSet C m f).Finite :=
  (idealCone_finite C f).subset fun _ hx ↦ (mem_iTwoSet_iff.mp hx).1

/-- The finite set $I_2(\mathbf{f})$. -/
noncomputable def iTwoSetFinset {p : ℕ} (C : AddSubmonoid (Fin p → ℕ))
    (m : MonomialOrder (Fin p)) (f : Fin p → ℕ) : Finset (Fin p → ℕ) :=
  (iTwoSet_finite C m f).toFinset

/-- Membership in `iTwoSetFinset C m f`. -/
@[simp]
lemma mem_iTwoSetFinset_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} {f x : Fin p → ℕ} :
    x ∈ iTwoSetFinset C m f ↔ x ∈ iTwoSet C m f :=
  (iTwoSet_finite C m f).mem_toFinset

/-- Coercion of `iTwoSetFinset C m f` to a set equals `iTwoSet C m f`. -/
@[simp]
lemma coe_iTwoSetFinset {p : ℕ} (C : AddSubmonoid (Fin p → ℕ))
    (m : MonomialOrder (Fin p)) (f : Fin p → ℕ) :
    (iTwoSetFinset C m f : Set (Fin p → ℕ)) = iTwoSet C m f :=
  (iTwoSet_finite C m f).coe_toFinset

/-- `0` never belongs to `iOneSet C m f`. -/
lemma zero_notMem_iOneSet {p : ℕ} (C : AddSubmonoid (Fin p → ℕ))
    (m : MonomialOrder (Fin p)) (f : Fin p → ℕ) :
    (0 : Fin p → ℕ) ∉ iOneSet C m f :=
  fun h ↦ (mem_iOneSet_iff.mp h).2.1 rfl

/-- `0` never belongs to `iTwoSet C m f`. -/
lemma zero_notMem_iTwoSet {p : ℕ} (C : AddSubmonoid (Fin p → ℕ))
    (m : MonomialOrder (Fin p)) (f : Fin p → ℕ) :
    (0 : Fin p → ℕ) ∉ iTwoSet C m f := by
  intro h
  have hlt := (mem_iTwoSet_iff.mp h).2
  simp only [map_zero, smul_zero] at hlt
  exact not_le_of_gt hlt (zero_le_ordSyn m f)

/-- `iOneSet C m f` and `iTwoSet C m f` are disjoint. -/
lemma iOneSet_disjoint_iTwoSet {p : ℕ} (C : AddSubmonoid (Fin p → ℕ))
    (m : MonomialOrder (Fin p)) (f : Fin p → ℕ) :
    Disjoint (iOneSet C m f) (iTwoSet C m f) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    not_le_of_gt (mem_iTwoSet_iff.mp h2).2 (mem_iOneSet_iff.mp h1).2.2

/-- The nonzero elements of `idealCone C f` partition into `iOneSet C m f ∪ iTwoSet C m f`. -/
lemma iOneSet_union_iTwoSet {p : ℕ} (C : AddSubmonoid (Fin p → ℕ))
    (m : MonomialOrder (Fin p)) (f : Fin p → ℕ) :
    {x ∈ idealCone C f | x ≠ 0} = iOneSet C m f ∪ iTwoSet C m f := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, mem_iOneSet_iff, mem_iTwoSet_iff]
  constructor
  · rintro ⟨hx, hx0⟩
    rcases le_or_gt (2 • ordSyn m x) (ordSyn m f) with hle | hlt
    · exact Or.inl ⟨hx, hx0, hle⟩
    · exact Or.inr ⟨hx, hlt⟩
  · rintro (⟨hx, hx0, _⟩ | ⟨hx, hlt⟩)
    · exact ⟨hx, hx0⟩
    · refine ⟨hx, fun hx0 ↦ ?_⟩
      subst hx0
      simp only [map_zero, smul_zero] at hlt
      exact not_le_of_gt hlt (zero_le_ordSyn m f)

/-! ### The root semigroup $S(\mathbf{f})$ and irreducibility -/

/-- The root irreducible $\mathcal{C}$-semigroup $S(\mathbf{f}) = (\mathcal{C} \setminus
\{\mathbf{f}\}) \setminus I_1(\mathbf{f})$ for $\mathbf{f} \neq 0$. -/
def rootSemigroup {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p → ℕ) (hf0 : f ≠ 0) : AddSubmonoid (Fin p → ℕ) where
  carrier := ((C : Set (Fin p → ℕ)) \ {f}) \ iOneSet C m f
  zero_mem' := ⟨⟨zero_mem C, fun h0 ↦ hf0 (Set.mem_singleton_iff.mp h0).symm⟩,
    zero_notMem_iOneSet C m f⟩
  add_mem' {a b} ha hb := by
    have haC : a ∈ C := ha.1.1
    have hbC : b ∈ C := hb.1.1
    by_cases ha0 : a = 0
    · simpa [ha0] using hb
    · by_cases hb0 : b = 0
      · simpa [hb0] using ha
      · have hnotrel : ¬ relLe C (a + b) f := by
          intro hrel
          have ha_id : a ∈ idealCone C f := mem_idealCone_iff.mpr
            ⟨haC, relLe_trans (fun _ hu _ hv ↦ add_mem hu hv) ⟨b, hbC, rfl⟩ hrel⟩
          have hb_id : b ∈ idealCone C f := mem_idealCone_iff.mpr
            ⟨hbC, relLe_trans (fun _ hu _ hv ↦ add_mem hu hv) ⟨a, haC, add_comm b a⟩ hrel⟩
          have ha_two : ordSyn m f < 2 • ordSyn m a := by
            rcases (Set.ext_iff.mp (iOneSet_union_iTwoSet C m f) a).mp ⟨ha_id, ha0⟩ with
              h1 | h2
            · exact (ha.2 h1).elim
            · exact (mem_iTwoSet_iff.mp h2).2
          have hb_two : ordSyn m f < 2 • ordSyn m b := by
            rcases (Set.ext_iff.mp (iOneSet_union_iTwoSet C m f) b).mp ⟨hb_id, hb0⟩ with
              h1 | h2
            · exact (hb.2 h1).elim
            · exact (mem_iTwoSet_iff.mp h2).2
          have hlt_sum : 2 • ordSyn m f < 2 • ordSyn m (a + b) := by
            rw [two_nsmul, map_add, smul_add]
            exact add_lt_add_of_lt_of_le ha_two hb_two.le
          have hle_sum : 2 • ordSyn m (a + b) ≤ 2 • ordSyn m f := by
            by_contra! hgt
            have hgt' := (nsmul_ordSyn_lt_nsmul_iff m (Nat.succ_pos 1) (a := f) (b := a + b)).mp hgt
            exact not_lt_of_ge (ordSyn_monotone m (le_of_relLe hrel)) hgt'
          exact not_le_of_gt hlt_sum hle_sum
        refine ⟨⟨add_mem haC hbC, fun hab_f ↦ ?_⟩, fun hI1 ↦ ?_⟩
        · have heq : a + b = f := Set.mem_singleton_iff.mp hab_f
          exact hnotrel (heq ▸ relLe_refl (zero_mem C) f)
        · exact hnotrel (mem_idealCone_iff.mp (mem_iOneSet_iff.mp hI1).1).2

/-- Membership in `rootSemigroup`. -/
lemma mem_rootSemigroup_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} {f x : Fin p → ℕ} {hf0 : f ≠ 0} :
    x ∈ rootSemigroup C m f hf0 ↔ x ∈ C ∧ x ≠ f ∧ x ∉ iOneSet C m f :=
  and_assoc

/-- Carrier of `rootSemigroup`. -/
@[simp]
lemma coe_rootSemigroup {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p → ℕ) (hf0 : f ≠ 0) :
    (rootSemigroup C m f hf0 : Set (Fin p → ℕ)) =
      ((C : Set (Fin p → ℕ)) \ {f}) \ iOneSet C m f := by
  ext x
  simp only [SetLike.mem_coe, mem_rootSemigroup_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    and_assoc]

/-- `rootSemigroup C m f hf0` is a $\mathcal{C}$-semigroup whenever `C` is an integer cone. -/
theorem isCSemigroup_rootSemigroup {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerCone C) (m : MonomialOrder (Fin p)) {f : Fin p → ℕ} (hf0 : f ≠ 0) :
    IsCSemigroup C (rootSemigroup C m f hf0) where
  cone := hC
  le _ hx := (mem_rootSemigroup_iff.mp hx).1
  finite_gaps := by
    refine ((iOneSet_finite C m f).insert f).subset fun x hx ↦ ?_
    obtain ⟨hxC, hxS⟩ := hx
    by_cases hxf : x = f
    · rw [hxf]
      exact Set.mem_insert f _
    · apply Set.mem_insert_of_mem
      by_contra hx1
      exact hxS (mem_rootSemigroup_iff.mpr ⟨hxC, hxf, hx1⟩)

/-- The gap set of `rootSemigroup C m f hf0` is `{f} ∪ iOneSet C m f` when `f ∈ C`. -/
lemma gapSet_rootSemigroup {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (m : MonomialOrder (Fin p)) {f : Fin p → ℕ} (hfC : f ∈ C) (hf0 : f ≠ 0) :
    gapSet C (rootSemigroup C m f hf0) = insert f (iOneSet C m f) := by
  ext x
  rw [mem_gapSet_iff, mem_rootSemigroup_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨hxC, hnot⟩
    by_cases hxf : x = f
    · exact Or.inl hxf
    · right
      by_contra hx1
      exact hnot ⟨hxC, hxf, hx1⟩
  · rintro (rfl | hx1)
    · exact ⟨hfC, fun h ↦ h.2.1 rfl⟩
    · exact ⟨(mem_idealCone_iff.mp (mem_iOneSet_iff.mp hx1).1).1, fun h ↦ h.2.2 hx1⟩

/-- `f` is the Frobenius vector of `rootSemigroup C m f hf0` with respect to every monomial
order `m'`. -/
theorem isFrobeniusVector_rootSemigroup {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (m m' : MonomialOrder (Fin p)) {f : Fin p → ℕ} (hfC : f ∈ C) (hf0 : f ≠ 0) :
    IsFrobeniusVector C (rootSemigroup C m f hf0) m' f := by
  refine (isFrobeniusVector_iff _ _ _ _).mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [gapSet_rootSemigroup m hfC hf0]
    exact Set.mem_insert f _
  · rw [gapSet_rootSemigroup m hfC hf0, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx1
    · exact le_rfl
    · exact ordSyn_monotone m' (le_of_relLe (mem_idealCone_iff.mp (mem_iOneSet_iff.mp hx1).1).2)

/-- A $\mathcal{C}$-semigroup `S` is irreducible (with respect to `m`) when it admits a Frobenius
vector `f` and its pseudo-Frobenius set is either `{f}` (symmetric) or `{f, half}` with
`2 • half = f` (pseudo-symmetric). -/
def IsIrreduciblePF {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p)) :
    Prop :=
  ∃ f : Fin p → ℕ, IsFrobeniusVector C S m f ∧
    (pseudoFrobeniusSet C S = {f} ∨
      ∃ half : Fin p → ℕ, 2 • half = f ∧ pseudoFrobeniusSet C S = {f, half})

/-- Definitional unfolding of `IsIrreduciblePF`. -/
lemma isIrreduciblePF_iff {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p)) :
    IsIrreduciblePF C S m ↔
      ∃ f : Fin p → ℕ, IsFrobeniusVector C S m f ∧
        (pseudoFrobeniusSet C S = {f} ∨
          ∃ half : Fin p → ℕ, 2 • half = f ∧ pseudoFrobeniusSet C S = {f, half}) :=
  Iff.rfl

private lemma pseudoFrobeniusSet_eq_of_isIrreduciblePF {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hSirr : IsIrreduciblePF C S m) (hf : IsFrobeniusVector C S m f) :
    pseudoFrobeniusSet C S = {f} ∨
      ∃ half : Fin p → ℕ, 2 • half = f ∧ pseudoFrobeniusSet C S = {f, half} := by
  obtain ⟨f₀, hf₀, hcases⟩ := (isIrreduciblePF_iff C S m).mp hSirr
  have heq : f₀ = f := hf₀.unique hf
  simpa [heq] using hcases

/-- The root semigroup `rootSemigroup C m f hf0` is irreducible. -/
theorem rootSemigroup_isIrreduciblePF {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerCone C) (m : MonomialOrder (Fin p)) {f : Fin p → ℕ} (hfC : f ∈ C)
    (hf0 : f ≠ 0) :
    IsIrreduciblePF C (rootSemigroup C m f hf0) m := by
  let S := rootSemigroup C m f hf0
  have hS : IsCSemigroup C S := isCSemigroup_rootSemigroup hC m hf0
  have hf : IsFrobeniusVector C S m f := isFrobeniusVector_rootSemigroup m m hfC hf0
  have hf_pf : f ∈ pseudoFrobeniusSet C S := frobeniusVector_mem_pseudoFrobeniusSet hS hf
  have hpf_sub : ∀ g ∈ pseudoFrobeniusSet C S, g = f ∨ 2 • g = f := by
    intro g hg
    by_cases hgf : g = f
    · exact Or.inl hgf
    · right
      have hg_gap : g ∈ gapSet C S := (mem_pseudoFrobeniusSet_iff.mp hg).1
      rw [gapSet_rootSemigroup m hfC hf0, Set.mem_insert_iff] at hg_gap
      have hg1 : g ∈ iOneSet C m f := hg_gap.resolve_left hgf
      obtain ⟨⟨hgC, r, hrC, hgr⟩, hg0, h2g⟩ := mem_iOneSet_iff.mp hg1
      have hr0 : r ≠ 0 := by
        intro hr0
        subst hr0
        rw [add_zero] at hgr
        exact hgf hgr
      have hr_notS : r ∉ S := by
        intro hrS
        have hfS : f ∈ S := hgr ▸ (mem_pseudoFrobeniusSet_iff.mp hg).2 r hrS hr0
        exact (mem_gapSet_iff.mp ((isFrobeniusVector_iff _ _ _ _).mp hf).1).2 hfS
      have hr_gap : r ∈ gapSet C S := mem_gapSet_iff.mpr ⟨hrC, hr_notS⟩
      rw [gapSet_rootSemigroup m hfC hf0, Set.mem_insert_iff] at hr_gap
      have hrf : r ≠ f := by
        intro hrf
        subst hrf
        have hg0' : g = 0 := add_right_cancel (b := r) (hgr.trans (zero_add r).symm)
        exact hg0 hg0'
      have hr1 : r ∈ iOneSet C m f := hr_gap.resolve_left hrf
      have h2r : 2 • ordSyn m r ≤ ordSyn m f := (mem_iOneSet_iff.mp hr1).2.2
      have hgr_eq : g = r := two_smul_ordSyn_eq_of_add_eq m hgr h2g h2r
      rw [← hgr_eq, ← two_nsmul] at hgr
      exact hgr
  refine (isIrreduciblePF_iff C S m).mpr ⟨f, hf, ?_⟩
  by_cases hhalf : ∃ half : Fin p → ℕ, 2 • half = f
  · obtain ⟨half, h2⟩ := hhalf
    right
    refine ⟨half, h2, ?_⟩
    have hhalfC : half ∈ C := (hC.nsmul_mem_iff (by omega) half).mp (h2 ▸ hfC)
    have hhalf0 : half ≠ 0 := by
      intro h0
      subst h0
      simp only [smul_zero] at h2
      exact hf0 h2.symm
    have hhalf1 : half ∈ iOneSet C m f := by
      refine mem_iOneSet_iff.mpr ⟨mem_idealCone_iff.mpr ⟨hhalfC, ⟨half, hhalfC, ?_⟩⟩, hhalf0, ?_⟩
      · rw [← two_nsmul, h2]
      · rw [← map_nsmul, h2]
    have hhalf_pf : half ∈ pseudoFrobeniusSet C S := by
      refine mem_pseudoFrobeniusSet_iff.mpr ⟨?_, fun s hs hs0 ↦ ?_⟩
      · rw [gapSet_rootSemigroup m hfC hf0]
        exact Set.mem_insert_of_mem _ hhalf1
      · by_contra hnotS
        have hsC : s ∈ C := hS.le hs
        have hsum_gap : half + s ∈ gapSet C S :=
          mem_gapSet_iff.mpr ⟨add_mem hhalfC hsC, hnotS⟩
        rw [gapSet_rootSemigroup m hfC hf0, Set.mem_insert_iff] at hsum_gap
        rcases hsum_gap with heq | hsum1
        · have hs_eq : s = half := add_left_cancel (heq.trans (two_nsmul half ▸ h2).symm)
          have hhalf_gap : half ∈ gapSet C S := by
            rw [gapSet_rootSemigroup m hfC hf0]
            exact Set.mem_insert_of_mem _ hhalf1
          exact (mem_gapSet_iff.mp hhalf_gap).2 (hs_eq ▸ hs)
        · have hle := (mem_iOneSet_iff.mp hsum1).2.2
          rw [← h2, map_nsmul] at hle
          have hlt : 2 • ordSyn m half < 2 • ordSyn m (half + s) := by
            rw [nsmul_ordSyn_lt_nsmul_iff m (by omega), map_add]
            exact lt_add_of_pos_right _ ((zero_lt_ordSyn_iff m s).mpr hs0)
          exact not_lt_of_ge hle hlt
    ext g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hg
      rcases hpf_sub g hg with rfl | h2g
      · exact Or.inl rfl
      · right
        have h2eq : 2 • g = 2 • half := h2g.trans h2.symm
        ext i
        have hi : 2 * g i = 2 * half i := by simpa using congr_fun h2eq i
        omega
    · rintro (rfl | rfl)
      · exact hf_pf
      · exact hhalf_pf
  · left
    ext g
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hg
      rcases hpf_sub g hg with rfl | h2g
      · rfl
      · exact (hhalf ⟨g, h2g⟩).elim
    · rintro rfl
      exact hf_pf

/-- Uniqueness of the root semigroup: any $\mathcal{C}$-semigroup `T` with Frobenius vector `f`
whose gaps are contained in `{f} ∪ iOneSet C m f` equals `rootSemigroup C m f hf0`. -/
theorem eq_rootSemigroup_of_gapSet_subset {p : ℕ} {C T : AddSubmonoid (Fin p → ℕ)}
    (hT : IsCSemigroup C T) {m m' : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hfT : IsFrobeniusVector C T m' f) (hf0 : f ≠ 0)
    (hsub : gapSet C T ⊆ insert f (iOneSet C m f)) :
    T = rootSemigroup C m f hf0 := by
  have hf_gap : f ∈ gapSet C T := ((isFrobeniusVector_iff C T m' f).mp hfT).1
  have hfC : f ∈ C := (mem_gapSet_iff.mp hf_gap).1
  have hfT_not : f ∉ T := (mem_gapSet_iff.mp hf_gap).2
  have h1_notT : ∀ x ∈ iOneSet C m f, x ∉ T := by
    intro x hx1 hxT
    obtain ⟨⟨_, y, hyC, hxy⟩, hx0, h2x⟩ := mem_iOneSet_iff.mp hx1
    have hy_notT : y ∉ T := fun hyT ↦ hfT_not (hxy ▸ add_mem hxT hyT)
    have hy_gap : y ∈ gapSet C T := mem_gapSet_iff.mpr ⟨hyC, hy_notT⟩
    have hy_ins := hsub hy_gap
    rw [Set.mem_insert_iff] at hy_ins
    have hyf : y ≠ f := by
      intro hyf
      subst hyf
      exact hx0 (add_right_cancel (b := y) (hxy.trans (zero_add y).symm))
    have hy1 : y ∈ iOneSet C m f := hy_ins.resolve_left hyf
    have h2y : 2 • ordSyn m y ≤ ordSyn m f := (mem_iOneSet_iff.mp hy1).2.2
    have hxy_eq : x = y := two_smul_ordSyn_eq_of_add_eq m hxy h2x h2y
    exact hy_notT (hxy_eq ▸ hxT)
  ext x
  rw [mem_rootSemigroup_iff]
  constructor
  · intro hxT
    refine ⟨hT.le hxT, fun hxf ↦ hfT_not (hxf ▸ hxT), fun hx1 ↦ h1_notT x hx1 hxT⟩
  · rintro ⟨hxC, hxf, hx1⟩
    by_contra hx_notT
    rcases (Set.mem_insert_iff.mp (hsub (mem_gapSet_iff.mpr ⟨hxC, hx_notT⟩))) with rfl | hx1'
    · exact hxf rfl
    · exact hx1 hx1'

/-! ### Son construction and preservation of irreducibility -/

private def semIdealBelow {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (f : Fin p → ℕ) :
    Set (Fin p → ℕ) :=
  {s ∈ S | relLe C s f}

private lemma semIdealBelow_finite {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (f : Fin p → ℕ) :
    (semIdealBelow C S f).Finite := by
  let box : Finset (Fin p → ℕ) := Fintype.piFinset fun i : Fin p ↦ Finset.range (f i + 1)
  refine box.finite_toSet.subset fun s hs ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact le_of_relLe hs.2 i

private noncomputable def semIdealBelowFinset {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (f : Fin p → ℕ) : Finset (Fin p → ℕ) :=
  (semIdealBelow_finite C S f).toFinset

private lemma mem_semIdealBelowFinset_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {f s : Fin p → ℕ} :
    s ∈ semIdealBelowFinset C S f ↔ s ∈ S ∧ relLe C s f :=
  (semIdealBelow_finite C S f).mem_toFinset

private lemma natVecSub_mapsTo_gaps {p : ℕ} {C T : AddSubmonoid (Fin p → ℕ)}
    (hT : IsCSemigroup C T) {f : Fin p → ℕ} (hf_gap : f ∈ gapSet C T) :
    Set.MapsTo (natVecSub f) (semIdealBelowFinset C T f : Set (Fin p → ℕ))
      (gaps C T hT : Set (Fin p → ℕ)) := by
  intro s hs
  rw [Finset.mem_coe, mem_semIdealBelowFinset_iff] at hs
  obtain ⟨hsT, r, hrC, hsr⟩ := hs
  rw [Finset.mem_coe, mem_gaps_iff, mem_gapSet_iff]
  have hr_eq : natVecSub f s = r := natVecSub_eq_of_add_eq hsr
  rw [hr_eq]
  refine ⟨hrC, fun hrT ↦ (mem_gapSet_iff.mp hf_gap).2 (hsr ▸ add_mem hsT hrT)⟩

private lemma natVecSub_injOn_semIdealBelow {p : ℕ} {C T : AddSubmonoid (Fin p → ℕ)}
    {f : Fin p → ℕ} :
    Set.InjOn (natVecSub f) (semIdealBelowFinset C T f : Set (Fin p → ℕ)) := by
  intro s₁ hs₁ s₂ hs₂ heq
  rw [Finset.mem_coe, mem_semIdealBelowFinset_iff] at hs₁ hs₂
  obtain ⟨r₁, -, hsr₁⟩ := hs₁.2
  obtain ⟨r₂, -, hsr₂⟩ := hs₂.2
  have hsub₁ : s₁ + natVecSub f s₁ = f := add_natVecSub_of_add_eq hsr₁
  have hsub₂ : s₂ + natVecSub f s₂ = f := add_natVecSub_of_add_eq hsr₂
  rw [heq] at hsub₁
  exact add_right_cancel (hsub₁.trans hsub₂.symm)

private lemma image_natVecSub_eq_gaps_of_pf_singleton {p : ℕ}
    {C T : AddSubmonoid (Fin p → ℕ)} (hT : IsCSemigroup C T) {m : MonomialOrder (Fin p)}
    {f : Fin p → ℕ} (hf : IsFrobeniusVector C T m f)
    (hPF : pseudoFrobeniusSet C T = {f}) :
    (semIdealBelowFinset C T f).image (natVecSub f) = gaps C T hT := by
  have hf_gap : f ∈ gapSet C T := ((isFrobeniusVector_iff C T m f).mp hf).1
  ext y
  rw [Finset.mem_image, mem_gaps_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact mem_gaps_iff.mp (Finset.mem_coe.mp (natVecSub_mapsTo_gaps hT hf_gap hs))
  · intro hy
    obtain ⟨g, hgPF, s, hsT, hys⟩ := exists_pseudoFrobenius_add_eq_of_mem_gapSet hT m hy
    have hgf : g = f := by
      rw [hPF, Set.mem_singleton_iff] at hgPF
      exact hgPF
    subst hgf
    refine ⟨s, mem_semIdealBelowFinset_iff.mpr
        ⟨hsT, relLe_iff.mpr ⟨y, (mem_gapSet_iff.mp hy).1, ?_⟩⟩, ?_⟩
    · rw [add_comm, hys]
    · exact natVecSub_eq_of_add_eq (add_comm y s ▸ hys)

private lemma pf_singleton_of_card_eq {p : ℕ} {C T : AddSubmonoid (Fin p → ℕ)}
    (hT : IsCSemigroup C T) {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hf : IsFrobeniusVector C T m f)
    (hcard : (gaps C T hT).card = (semIdealBelowFinset C T f).card) :
    pseudoFrobeniusSet C T = {f} := by
  have hf_gap : f ∈ gapSet C T := ((isFrobeniusVector_iff C T m f).mp hf).1
  have himg_sub : (semIdealBelowFinset C T f).image (natVecSub f) ⊆ gaps C T hT := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
    exact Finset.mem_coe.mp (natVecSub_mapsTo_gaps hT hf_gap hs)
  have himg_card :
      ((semIdealBelowFinset C T f).image (natVecSub f)).card =
        (semIdealBelowFinset C T f).card :=
    Finset.card_image_of_injOn natVecSub_injOn_semIdealBelow
  have himg_eq : (semIdealBelowFinset C T f).image (natVecSub f) = gaps C T hT :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · intro hyPF
    by_contra hyf
    have hy_gaps : y ∈ (semIdealBelowFinset C T f).image (natVecSub f) := by
      rw [himg_eq, mem_gaps_iff]
      exact (mem_pseudoFrobeniusSet_iff.mp hyPF).1
    obtain ⟨s, hs, hsub⟩ := Finset.mem_image.mp hy_gaps
    rw [mem_semIdealBelowFinset_iff] at hs
    obtain ⟨r, -, hsr⟩ := relLe_iff.mp hs.2
    have hsf : s + y = f := hsub ▸ add_natVecSub_of_add_eq hsr
    have hs0 : s ≠ 0 := by
      intro hs0
      subst hs0
      rw [zero_add] at hsf
      exact hyf hsf
    have hfT : f ∈ T := (add_comm s y ▸ hsf) ▸ (mem_pseudoFrobeniusSet_iff.mp hyPF).2 s hs.1 hs0
    exact (mem_gapSet_iff.mp hf_gap).2 hfT
  · rintro rfl
    exact frobeniusVector_mem_pseudoFrobeniusSet hT hf

private lemma image_natVecSub_eq_gaps_erase_of_pf_pair {p : ℕ}
    {C T : AddSubmonoid (Fin p → ℕ)} (hT : IsCSemigroup C T) {m : MonomialOrder (Fin p)}
    {f half : Fin p → ℕ} (hf : IsFrobeniusVector C T m f) (h2 : 2 • half = f)
    (hPF : pseudoFrobeniusSet C T = {f, half}) :
    (semIdealBelowFinset C T f).image (natVecSub f) = (gaps C T hT).erase half := by
  have hf_gap : f ∈ gapSet C T := ((isFrobeniusVector_iff C T m f).mp hf).1
  have hhalf_pf : half ∈ pseudoFrobeniusSet C T := by
    rw [hPF]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton half)
  have hhalf_gap : half ∈ gapSet C T := (mem_pseudoFrobeniusSet_iff.mp hhalf_pf).1
  ext y
  rw [Finset.mem_image, Finset.mem_erase, mem_gaps_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hy_gap : natVecSub f s ∈ gapSet C T :=
      mem_gaps_iff.mp (Finset.mem_coe.mp (natVecSub_mapsTo_gaps hT hf_gap hs))
    refine ⟨fun heq ↦ ?_, hy_gap⟩
    rw [mem_semIdealBelowFinset_iff] at hs
    obtain ⟨r, -, hsr⟩ := hs.2
    have hsum : s + half = f := heq ▸ add_natVecSub_of_add_eq hsr
    have hs_eq : s = half := add_right_cancel (hsum.trans (two_nsmul half ▸ h2).symm)
    exact (mem_gapSet_iff.mp hhalf_gap).2 (hs_eq ▸ hs.1)
  · rintro ⟨hy_half, hy_gap⟩
    obtain ⟨g, hgPF, s, hsT, hys⟩ := exists_pseudoFrobenius_add_eq_of_mem_gapSet hT m hy_gap
    rw [hPF, Set.mem_insert_iff, Set.mem_singleton_iff] at hgPF
    rcases hgPF with rfl | hgh
    · refine ⟨s, mem_semIdealBelowFinset_iff.mpr
          ⟨hsT, relLe_iff.mpr ⟨y, (mem_gapSet_iff.mp hy_gap).1, ?_⟩⟩, ?_⟩
      · rw [add_comm, hys]
      · exact natVecSub_eq_of_add_eq (add_comm y s ▸ hys)
    · rw [hgh] at hys
      have hs0 : s ≠ 0 := by
        intro hs0
        subst hs0
        rw [add_zero] at hys
        exact hy_half hys
      have hshalf : s + half ∈ T := (add_comm half s) ▸
        (mem_pseudoFrobeniusSet_iff.mp hhalf_pf).2 s hsT hs0
      have hsum : (s + half) + y = f := by
        rw [add_comm (s + half) y, ← add_assoc, hys, ← two_nsmul, h2]
      refine ⟨s + half, mem_semIdealBelowFinset_iff.mpr
          ⟨hshalf, relLe_iff.mpr ⟨y, (mem_gapSet_iff.mp hy_gap).1, hsum⟩⟩,
        natVecSub_eq_of_add_eq hsum⟩

private lemma pf_pair_of_card_eq_succ {p : ℕ} {C T : AddSubmonoid (Fin p → ℕ)}
    (hT : IsCSemigroup C T) {m : MonomialOrder (Fin p)} {f half : Fin p → ℕ}
    (hf : IsFrobeniusVector C T m f) (h2 : 2 • half = f) (hhalf_notT : half ∉ T)
    (hcard : (gaps C T hT).card = (semIdealBelowFinset C T f).card + 1) :
    pseudoFrobeniusSet C T = {f, half} := by
  have hf_gap : f ∈ gapSet C T := ((isFrobeniusVector_iff C T m f).mp hf).1
  have hhalfC : half ∈ C :=
    (hT.cone.nsmul_mem_iff (by omega) half).mp (h2 ▸ (mem_gapSet_iff.mp hf_gap).1)
  have hhalf_gap : half ∈ gapSet C T := mem_gapSet_iff.mpr ⟨hhalfC, hhalf_notT⟩
  have hhalf_gaps : half ∈ gaps C T hT := mem_gaps_iff.mpr hhalf_gap
  have himg_sub : (semIdealBelowFinset C T f).image (natVecSub f) ⊆ (gaps C T hT).erase half := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
    refine Finset.mem_erase.mpr
      ⟨fun heq ↦ ?_, Finset.mem_coe.mp (natVecSub_mapsTo_gaps hT hf_gap hs)⟩
    rw [mem_semIdealBelowFinset_iff] at hs
    obtain ⟨r, -, hsr⟩ := hs.2
    have hsum : s + half = f := heq ▸ add_natVecSub_of_add_eq hsr
    have hs_eq : s = half := add_right_cancel (hsum.trans (two_nsmul half ▸ h2).symm)
    exact hhalf_notT (hs_eq ▸ hs.1)
  have himg_card :
      ((semIdealBelowFinset C T f).image (natVecSub f)).card =
        (semIdealBelowFinset C T f).card :=
    Finset.card_image_of_injOn natVecSub_injOn_semIdealBelow
  have herase_card : ((gaps C T hT).erase half).card = (semIdealBelowFinset C T f).card := by
    have h1 := Finset.card_erase_add_one hhalf_gaps
    omega
  have himg_eq : (semIdealBelowFinset C T f).image (natVecSub f) = (gaps C T hT).erase half :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hpf_sub : pseudoFrobeniusSet C T ⊆ {f, half} := by
    intro y hyPF
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hyf : y = f
    · exact Or.inl hyf
    · by_cases hyh : y = half
      · exact Or.inr hyh
      · exfalso
        have hy_er : y ∈ (semIdealBelowFinset C T f).image (natVecSub f) := by
          rw [himg_eq, Finset.mem_erase, mem_gaps_iff]
          exact ⟨hyh, (mem_pseudoFrobeniusSet_iff.mp hyPF).1⟩
        obtain ⟨s, hs, hsub⟩ := Finset.mem_image.mp hy_er
        rw [mem_semIdealBelowFinset_iff] at hs
        obtain ⟨r, -, hsr⟩ := relLe_iff.mp hs.2
        have hsf : s + y = f := hsub ▸ add_natVecSub_of_add_eq hsr
        have hs0 : s ≠ 0 := by
          intro hs0
          subst hs0
          rw [zero_add] at hsf
          exact hyf hsf
        have hfT : f ∈ T :=
          (add_comm s y ▸ hsf) ▸ (mem_pseudoFrobeniusSet_iff.mp hyPF).2 s hs.1 hs0
        exact (mem_gapSet_iff.mp hf_gap).2 hfT
  have hf_pf : f ∈ pseudoFrobeniusSet C T := frobeniusVector_mem_pseudoFrobeniusSet hT hf
  have hhalf_pf : half ∈ pseudoFrobeniusSet C T := by
    by_contra hnot
    have hsing : pseudoFrobeniusSet C T = {f} := by
      ext y
      rw [Set.mem_singleton_iff]
      refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hf_pf⟩
      rcases hpf_sub hy with rfl | rfl
      · rfl
      · exact (hnot hy).elim
    have himg_s := image_natVecSub_eq_gaps_of_pf_singleton hT hf hsing
    have hcard' : (gaps C T hT).card = (semIdealBelowFinset C T f).card := by
      rw [← himg_s, Finset.card_image_of_injOn natVecSub_injOn_semIdealBelow]
    omega
  ext y
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ hpf_sub hy, fun hy ↦ ?_⟩
  rcases hy with rfl | rfl
  · exact hf_pf
  · exact hhalf_pf

private lemma sonSemigroup_add_mem_aux {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hSirr : IsIrreduciblePF C S m)
    {f x : Fin p → ℕ} (hf : IsFrobeniusVector C S m f)
    (hx_min : x ∈ minGens S h.fg) (hx_le : relLe C x f)
    (h2x : ¬ relLe S f (2 • x)) (h3x : 3 • x ≠ 2 • f) (h4x : 4 • x ≠ 3 • f) :
    let r := natVecSub f x
    (∀ s ∈ S, s ≠ 0 → s ≠ x → r + s ∈ S ∧ r + s ≠ x) ∧
      (2 • r ∈ S ∧ 2 • r ≠ x) := by
  intro r
  obtain ⟨z, hzC, hxz⟩ := relLe_iff.mp hx_le
  have hrC : r ∈ C := by
    dsimp [r]
    rw [natVecSub_eq_of_add_eq hxz]
    exact hzC
  have hxr : x + r = f := add_natVecSub_of_add_eq hxz
  have hpf_cases := pseudoFrobeniusSet_eq_of_isIrreduciblePF hSirr hf
  have hmixed : ∀ s ∈ S, s ≠ 0 → s ≠ x → r + s ∈ S ∧ r + s ≠ x := by
    intro s hsS hs0 hsx
    refine ⟨?_, fun hrx ↦ ?_⟩
    · by_contra hnotS
      have hgap : r + s ∈ gapSet C S := mem_gapSet_iff.mpr ⟨add_mem hrC (h.le hsS), hnotS⟩
      obtain ⟨g, hgPF, s', hs'S, hsum⟩ := exists_pseudoFrobenius_add_eq_of_mem_gapSet h m hgap
      rcases hpf_cases with hsym | ⟨half, h2half, hpsym⟩
      · have hgf : g = f := by
          rw [hsym, Set.mem_singleton_iff] at hgPF
          exact hgPF
        rw [hgf] at hsum
        have hs_eq : s + s' = x := add_left_cancel (a := r) (by
          rw [← add_assoc, hsum, add_comm r x, hxr])
        rcases ((mem_minGens_iff h.fg).mp hx_min).2.2 s hsS s' hs'S hs_eq with rfl | rfl
        · exact hs0 rfl
        · rw [add_zero] at hs_eq
          exact hsx hs_eq
      · rw [hpsym, Set.mem_insert_iff, Set.mem_singleton_iff] at hgPF
        rcases hgPF with hgf | hgh
        · rw [hgf] at hsum
          have hs_eq : s + s' = x := add_left_cancel (a := r) (by
            rw [← add_assoc, hsum, add_comm r x, hxr])
          rcases ((mem_minGens_iff h.fg).mp hx_min).2.2 s hsS s' hs'S hs_eq with rfl | rfl
          · exact hs0 rfl
          · rw [add_zero] at hs_eq
            exact hsx hs_eq
        · rw [hgh] at hsum
          have h2sum : 2 • (r + s + s') = f := hsum.symm ▸ h2half
          have hrel : relLe S f (2 • x) := by
            refine relLe_iff.mpr ⟨2 • (s + s'), AddSubmonoid.nsmul_mem S (add_mem hsS hs'S) 2, ?_⟩
            ext i
            have hi1 := congr_fun hxr i
            have hi2 := congr_fun h2sum i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
            omega
          exact h2x hrel
    · apply h2x
      refine relLe_iff.mpr ⟨s, hsS, ?_⟩
      ext i
      have hi1 := congr_fun hxr i
      have hi2 := congr_fun hrx i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
      omega
  refine ⟨hmixed, ?_, fun h2rx ↦ h3x ?_⟩
  · by_contra hnotS
    have hgap : 2 • r ∈ gapSet C S := mem_gapSet_iff.mpr ⟨C.nsmul_mem hrC 2, hnotS⟩
    obtain ⟨g, hgPF, s, hsS, hsum⟩ := exists_pseudoFrobenius_add_eq_of_mem_gapSet h m hgap
    rcases hpf_cases with hsym | ⟨half, h2half, hpsym⟩
    · have hgf : g = f := by
        rw [hsym, Set.mem_singleton_iff] at hgPF
        exact hgPF
      rw [hgf] at hsum
      apply h2x
      refine relLe_iff.mpr ⟨s, hsS, ?_⟩
      ext i
      have hi1 := congr_fun hxr i
      have hi2 := congr_fun hsum i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
      omega
    · rw [hpsym, Set.mem_insert_iff, Set.mem_singleton_iff] at hgPF
      rcases hgPF with hgf | hgh
      · rw [hgf] at hsum
        apply h2x
        refine relLe_iff.mpr ⟨s, hsS, ?_⟩
        ext i
        have hi1 := congr_fun hxr i
        have hi2 := congr_fun hsum i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
        omega
      · rw [hgh] at hsum
        by_cases hs0 : s = 0
        · subst hs0
          rw [add_zero] at hsum
          apply h4x
          ext i
          have hi1 := congr_fun hxr i
          have hi2 := congr_fun hsum i
          have hi3 := congr_fun h2half i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 hi3 ⊢
          omega
        · have hhalf_pf : half ∈ pseudoFrobeniusSet C S := by
            rw [hpsym]
            exact Set.mem_insert_of_mem _ (Set.mem_singleton half)
          have hhs_S : half + s ∈ S :=
            (mem_pseudoFrobeniusSet_iff.mp hhalf_pf).2 s hsS hs0
          apply h2x
          refine relLe_iff.mpr ⟨half + s, hhs_S, ?_⟩
          ext i
          have hi1 := congr_fun hxr i
          have hi2 := congr_fun hsum i
          have hi3 := congr_fun h2half i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 hi3 ⊢
          omega
  · ext i
    have hi1 := congr_fun hxr i
    have hi2 := congr_fun h2rx i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
    omega

end

@[expose] public section

/-- The son semigroup $S' = (S \setminus \{\mathbf{x}\}) \cup \{\mathbf{f} - \mathbf{x}\}$ of an
irreducible $\mathcal{C}$-semigroup `S` with Frobenius vector `f`, constructed at a minimal
generator `x ∈ minGens S h.fg` with `x ≤_C f`, `¬ relLe S f (2 • x)`, `3 • x ≠ 2 • f`, and
`4 • x ≠ 3 • f`. -/
def sonSemigroup {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (h : IsCSemigroup C S)
    (m : MonomialOrder (Fin p)) (hSirr : IsIrreduciblePF C S m)
    {f : Fin p → ℕ} (hf : IsFrobeniusVector C S m f) (x : Fin p → ℕ)
    (hx_min : x ∈ minGens S h.fg) (hx_le : relLe C x f)
    (h2x : ¬ relLe S f (2 • x)) (h3x : 3 • x ≠ 2 • f) (h4x : 4 • x ≠ 3 • f) :
    AddSubmonoid (Fin p → ℕ) where
  carrier := insert (natVecSub f x) ((S : Set (Fin p → ℕ)) \ {x})
  zero_mem' := Set.mem_insert_of_mem _
    ⟨zero_mem S, fun h0 ↦ zero_notMem_minGens h.fg (Set.mem_singleton_iff.mp h0 ▸ hx_min)⟩
  add_mem' {a b} ha hb := by
    have ⟨hmixed, h2rS, h2rx⟩ :=
      sonSemigroup_add_mem_aux h m hSirr hf hx_min hx_le h2x h3x h4x
    rcases Set.mem_insert_iff.mp ha with rfl | ⟨haS, hax⟩ <;>
      rcases Set.mem_insert_iff.mp hb with rfl | ⟨hbS, hbx⟩
    · rw [← two_nsmul]
      exact Set.mem_insert_of_mem _ ⟨h2rS, h2rx⟩
    · by_cases hb0 : b = 0
      · subst hb0
        rw [add_zero]
        exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hmixed b hbS hb0 hbx)
    · by_cases ha0 : a = 0
      · subst ha0
        rw [zero_add]
        exact Set.mem_insert _ _
      · rw [add_comm]
        exact Set.mem_insert_of_mem _ (hmixed a haS ha0 hax)
    · refine Set.mem_insert_of_mem _ ⟨add_mem haS hbS, fun habx ↦ ?_⟩
      rcases ((mem_minGens_iff h.fg).mp hx_min).2.2 a haS b hbS
        (Set.mem_singleton_iff.mp habx) with rfl | rfl
      · rw [zero_add] at habx
        exact hbx habx
      · rw [add_zero] at habx
        exact hax habx

/-- Carrier of `sonSemigroup`. -/
@[simp]
lemma coe_sonSemigroup {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (h : IsCSemigroup C S)
    (m : MonomialOrder (Fin p)) (hSirr : IsIrreduciblePF C S m)
    {f : Fin p → ℕ} (hf : IsFrobeniusVector C S m f) (x : Fin p → ℕ)
    (hx_min : x ∈ minGens S h.fg) (hx_le : relLe C x f)
    (h2x : ¬ relLe S f (2 • x)) (h3x : 3 • x ≠ 2 • f) (h4x : 4 • x ≠ 3 • f) :
    (sonSemigroup C S h m hSirr hf x hx_min hx_le h2x h3x h4x : Set (Fin p → ℕ)) =
      insert (natVecSub f x) ((S : Set (Fin p → ℕ)) \ {x}) :=
  rfl

/-- `sonSemigroup` is a $\mathcal{C}$-semigroup. -/
theorem isCSemigroup_sonSemigroup {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} (h : IsCSemigroup C S)
    (m : MonomialOrder (Fin p)) (hSirr : IsIrreduciblePF C S m)
    {f : Fin p → ℕ} (hf : IsFrobeniusVector C S m f) {x : Fin p → ℕ}
    (hx_min : x ∈ minGens S h.fg) (hx_le : relLe C x f)
    (h2x : ¬ relLe S f (2 • x)) (h3x : 3 • x ≠ 2 • f) (h4x : 4 • x ≠ 3 • f) :
    IsCSemigroup C (sonSemigroup C S h m hSirr hf x hx_min hx_le h2x h3x h4x) where
  cone := h.cone
  le y hy := by
    rw [← SetLike.mem_coe, coe_sonSemigroup, Set.mem_insert_iff] at hy
    rcases hy with rfl | ⟨hyS, _⟩
    · obtain ⟨z, hzC, hxz⟩ := relLe_iff.mp hx_le
      exact (natVecSub_eq_of_add_eq hxz) ▸ hzC
    · exact h.le hyS
  finite_gaps := by
    refine (h.finite_gaps.insert x).subset fun y hy ↦ ?_
    rw [Set.mem_sdiff, coe_sonSemigroup, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, not_or] at hy
    by_cases hyx : y = x
    · rw [hyx]
      exact Set.mem_insert x _
    · apply Set.mem_insert_of_mem
      refine ⟨hy.1, fun hyS ↦ hy.2.2 ⟨hyS, hyx⟩⟩

/-- Gap set of `sonSemigroup`: `H(S') = insert x (H(S) \ {f - x})`. -/
lemma gapSet_sonSemigroup {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} (h : IsCSemigroup C S)
    (m : MonomialOrder (Fin p)) (hSirr : IsIrreduciblePF C S m)
    {f : Fin p → ℕ} (hf : IsFrobeniusVector C S m f) {x : Fin p → ℕ}
    (hx_min : x ∈ minGens S h.fg) (hx_le : relLe C x f)
    (h2x : ¬ relLe S f (2 • x)) (h3x : 3 • x ≠ 2 • f) (h4x : 4 • x ≠ 3 • f) :
    gapSet C (sonSemigroup C S h m hSirr hf x hx_min hx_le h2x h3x h4x) =
      insert x (gapSet C S \ {natVecSub f x}) := by
  obtain ⟨z, hzC, hxz⟩ := relLe_iff.mp hx_le
  have hxr : x + natVecSub f x = f := add_natVecSub_of_add_eq hxz
  have hxS : x ∈ S := ((mem_minGens_iff h.fg).mp hx_min).1
  have hxr_ne : x ≠ natVecSub f x := by
    intro heq
    apply h2x
    refine relLe_iff.mpr ⟨0, zero_mem S, ?_⟩
    ext i
    have hi1 := congr_fun hxr i
    have hi2 := congr_fun heq i
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
    omega
  ext y
  rw [mem_gapSet_iff]
  change y ∈ (C : Set (Fin p → ℕ)) ∧
      y ∉ (sonSemigroup C S h m hSirr hf x hx_min hx_le h2x h3x h4x : Set (Fin p → ℕ)) ↔
    y ∈ insert x (gapSet C S \ {natVecSub f x})
  rw [coe_sonSemigroup, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    Set.mem_insert_iff, Set.mem_sdiff, mem_gapSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hyC, hnot⟩
    by_cases hyx : y = x
    · exact Or.inl hyx
    · right
      refine ⟨⟨hyC, fun hyS ↦ hnot (Or.inr ⟨hyS, hyx⟩)⟩, fun hyr ↦ hnot (Or.inl hyr)⟩
  · rintro (rfl | ⟨⟨hyC, hyS⟩, hyr⟩)
    · refine ⟨h.le hxS, ?_⟩
      rintro (hxr' | ⟨_, hxx⟩)
      · exact hxr_ne hxr'
      · exact hxx rfl
    · refine ⟨hyC, ?_⟩
      rintro (hyr' | ⟨hyS', _⟩)
      · exact hyr hyr'
      · exact hyS hyS'

/-- `f` remains the Frobenius vector of `sonSemigroup`. -/
theorem isFrobeniusVector_sonSemigroup {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hSirr : IsIrreduciblePF C S m)
    {f : Fin p → ℕ} (hf : IsFrobeniusVector C S m f) {x : Fin p → ℕ}
    (hx_min : x ∈ minGens S h.fg) (hx_le : relLe C x f)
    (h2x : ¬ relLe S f (2 • x)) (h3x : 3 • x ≠ 2 • f) (h4x : 4 • x ≠ 3 • f) :
    IsFrobeniusVector C (sonSemigroup C S h m hSirr hf x hx_min hx_le h2x h3x h4x) m f := by
  obtain ⟨z, hzC, hxz⟩ := relLe_iff.mp hx_le
  have hrC : natVecSub f x ∈ C := by
    rw [natVecSub_eq_of_add_eq hxz]
    exact hzC
  have hxr : x + natVecSub f x = f := add_natVecSub_of_add_eq hxz
  have hx0 : x ≠ 0 := ((mem_minGens_iff h.fg).mp hx_min).2.1
  have hfr_ne : f ≠ natVecSub f x := by
    intro heq
    apply hx0
    apply add_right_cancel (b := f)
    rw [zero_add]
    conv_lhs => arg 2; rw [heq]
    exact hxr
  refine (isFrobeniusVector_iff _ _ _ _).mpr ⟨?_, fun y hy ↦ ?_⟩
  · rw [gapSet_sonSemigroup]
    exact Set.mem_insert_of_mem _ ⟨((isFrobeniusVector_iff C S m f).mp hf).1, hfr_ne⟩
  · rw [gapSet_sonSemigroup, Set.mem_insert_iff, Set.mem_sdiff] at hy
    rcases hy with hyx | ⟨hy_gap, _⟩
    · rw [hyx]
      exact ordSyn_monotone m (le_of_relLe ⟨natVecSub f x, hrC, hxr⟩)
    · exact ((isFrobeniusVector_iff C S m f).mp hf).2 y hy_gap

/-- **Proposition 11**: `sonSemigroup` is $\mathcal{C}$-irreducible. -/
theorem sonSemigroup_isIrreduciblePF {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hSirr : IsIrreduciblePF C S m)
    {f : Fin p → ℕ} (hf : IsFrobeniusVector C S m f) {x : Fin p → ℕ}
    (hx_min : x ∈ minGens S h.fg) (hx_le : relLe C x f)
    (h2x : ¬ relLe S f (2 • x)) (h3x : 3 • x ≠ 2 • f) (h4x : 4 • x ≠ 3 • f) :
    IsIrreduciblePF C (sonSemigroup C S h m hSirr hf x hx_min hx_le h2x h3x h4x) m := by
  classical
  let S' := sonSemigroup C S h m hSirr hf x hx_min hx_le h2x h3x h4x
  have hS' : IsCSemigroup C S' :=
    isCSemigroup_sonSemigroup h m hSirr hf hx_min hx_le h2x h3x h4x
  have hf' : IsFrobeniusVector C S' m f :=
    isFrobeniusVector_sonSemigroup h m hSirr hf hx_min hx_le h2x h3x h4x
  obtain ⟨z, hzC, hxz⟩ := relLe_iff.mp hx_le
  have hrC : natVecSub f x ∈ C := by
    rw [natVecSub_eq_of_add_eq hxz]
    exact hzC
  have hxr : x + natVecSub f x = f := add_natVecSub_of_add_eq hxz
  have hxS : x ∈ S := ((mem_minGens_iff h.fg).mp hx_min).1
  have hr_gap : natVecSub f x ∈ gapSet C S := by
    refine mem_gapSet_iff.mpr ⟨hrC, fun hrS ↦ ?_⟩
    exact (mem_gapSet_iff.mp ((isFrobeniusVector_iff C S m f).mp hf).1).2 (hxr ▸ add_mem hxS hrS)
  have hxr_ne : x ≠ natVecSub f x := by
    intro heq
    apply h2x
    refine relLe_iff.mpr ⟨0, zero_mem S, ?_⟩
    ext i
    have hi1 := congr_fun hxr i
    have hi2 := congr_fun heq i
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
    omega
  have hgaps_eq : gaps C S' hS' = insert x ((gaps C S h).erase (natVecSub f x)) := by
    apply Finset.coe_injective
    rw [coe_gaps, Finset.coe_insert, Finset.coe_erase, coe_gaps, gapSet_sonSemigroup]
  have hx_not_gap : x ∉ gapSet C S := fun hxgap ↦ (mem_gapSet_iff.mp hxgap).2 hxS
  have hcard_gaps : (gaps C S' hS').card = (gaps C S h).card := by
    rw [hgaps_eq, Finset.card_insert_of_notMem,
      Finset.card_erase_add_one (mem_gaps_iff.mpr hr_gap)]
    simp [hxr_ne, hx_not_gap]
  have hid_eq : semIdealBelowFinset C S' f =
      insert (natVecSub f x) ((semIdealBelowFinset C S f).erase x) := by
    ext y
    rw [mem_semIdealBelowFinset_iff, Finset.mem_insert, Finset.mem_erase,
      mem_semIdealBelowFinset_iff]
    change y ∈ (sonSemigroup C S h m hSirr hf x hx_min hx_le h2x h3x h4x : Set (Fin p → ℕ)) ∧
        relLe C y f ↔ y = natVecSub f x ∨ y ≠ x ∧ y ∈ S ∧ relLe C y f
    rw [coe_sonSemigroup, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | ⟨hyS, hyx⟩, hyf⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hyx, hyS, hyf⟩
    · rintro (rfl | ⟨hyx, hyS, hyf⟩)
      · exact ⟨Or.inl rfl, relLe_iff.mpr ⟨x, h.le hxS, add_comm (natVecSub f x) x ▸ hxr⟩⟩
      · exact ⟨Or.inr ⟨hyS, hyx⟩, hyf⟩
  have hx_id : x ∈ semIdealBelowFinset C S f :=
    mem_semIdealBelowFinset_iff.mpr ⟨hxS, relLe_iff.mpr ⟨natVecSub f x, hrC, hxr⟩⟩
  have hr_not_id : natVecSub f x ∉ semIdealBelowFinset C S f :=
    fun hid ↦ (mem_gapSet_iff.mp hr_gap).2 (mem_semIdealBelowFinset_iff.mp hid).1
  have hcard_id : (semIdealBelowFinset C S' f).card = (semIdealBelowFinset C S f).card := by
    rw [hid_eq, Finset.card_insert_of_notMem, Finset.card_erase_add_one hx_id]
    simp [hr_not_id]
  refine (isIrreduciblePF_iff C S' m).mpr ⟨f, hf', ?_⟩
  rcases pseudoFrobeniusSet_eq_of_isIrreduciblePF hSirr hf with hsym | ⟨half, h2half, hpsym⟩
  · left
    have himg := image_natVecSub_eq_gaps_of_pf_singleton h hf hsym
    have hcard_S : (gaps C S h).card = (semIdealBelowFinset C S f).card := by
      rw [← himg, Finset.card_image_of_injOn natVecSub_injOn_semIdealBelow]
    exact pf_singleton_of_card_eq hS' hf' (by omega)
  · right
    have hhalf_pf : half ∈ pseudoFrobeniusSet C S := by
      rw [hpsym]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton half)
    have hhalf_gap : half ∈ gapSet C S := (mem_pseudoFrobeniusSet_iff.mp hhalf_pf).1
    have hhalf_gaps : half ∈ gaps C S h := mem_gaps_iff.mpr hhalf_gap
    have himg := image_natVecSub_eq_gaps_erase_of_pf_pair h hf h2half hpsym
    have hcard_S : (gaps C S h).card = (semIdealBelowFinset C S f).card + 1 := by
      have hc1 := Finset.card_erase_add_one hhalf_gaps
      have hc2 : ((gaps C S h).erase half).card = (semIdealBelowFinset C S f).card := by
        rw [← himg, Finset.card_image_of_injOn natVecSub_injOn_semIdealBelow]
      omega
    have hhalf_notS' : half ∉ S' := by
      change half ∉ (sonSemigroup C S h m hSirr hf x hx_min hx_le h2x h3x h4x : Set (Fin p → ℕ))
      rw [coe_sonSemigroup, Set.mem_insert_iff, Set.mem_sdiff]
      rintro (hr_half | ⟨hhalfS, _⟩)
      · apply h2x
        refine relLe_iff.mpr ⟨0, zero_mem S, ?_⟩
        ext i
        have hi1 := congr_fun h2half i
        have hi2 := congr_fun hr_half i
        have hi3 := congr_fun hxr i
        simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 hi3 ⊢
        omega
      · exact (mem_gapSet_iff.mp hhalf_gap).2 hhalfS
    exact ⟨half, h2half, pf_pair_of_card_eq_succ hS' hf' h2half hhalf_notS' (by omega)⟩

end


end Papers.arxiv_2305_05044
