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
# Fundamental Gaps, Gap-Determined Semigroups, and Complement Recognition

This module formalizes Section 5 ("Fundamental gaps of $\mathcal{C}$-semigroups") of
García-García, Marín-Aragón, Sánchez-Loureiro, and Vigneron-Tenorio (*Some properties of affine
$\mathcal{C}$-semigroups*, `arXiv:2305.05044`).

## Main declarations

- `radicalClosure`, `radicalClosure_finite`, `radicalClosureFinset`: the radical closure
  $D(X) = \{\mathbf{a} \in \mathcal{C} \mid \exists n > 0,\ n\mathbf{a} \in X\}$ and its
  finiteness for finite `X`.
- `isCSemigroup_sdiff_iff`, `isCSemigroup_sdiff_iff_add`, `alg2Check`, `alg2Check_eq_true_iff`:
  characterization of when $\mathcal{C} \setminus X$ is a $\mathcal{C}$-semigroup and correctness
  of the complement-check algorithm.
- `removeList`, `removeMinGen_fg`, `chain_isCSemigroup_and_mem_minGens`, `alg3RemoveList`,
  `alg3Valid`, `alg3Valid_eq_some_iff`: descending generator-removal chain along a monomial order
  and correctness of the recursive minimal-generator algorithm.
- `mem_specialGapSet_of_mem_maximalsRelLe_sdiff`,
  `isMaximal_with_gaps_superset_iff_specialGapSet_subset`: special-gap maximality characterization.
- `DeterminesGaps`, `exists_determinesGaps_iff`, `determinesGaps_iff_fundamentalGapSet_subset`,
  `determinesGaps_fundamentalGapSet`: sets determining $\mathcal{H}(S)$, complement closure
  criterion, and characterization via $\mathrm{FG}(S) \subseteq X$.
- `specialGapSet_eq_maximalsRelLe_fundamentalGapSet`, `specialGaps_eq_filter_fundamentalGaps`,
  `isIrreduciblePF_iff_card_specialGaps_eq_one`,
  `isIrreduciblePF_iff_card_filter_fundamentalGaps_eq_one`,
  `isIrreduciblePF_iff_encard_maximalsRelLe_fundamentalGapSet_eq_one`: $\mathrm{SG}(S) =
  \max_{\le_S} \mathrm{FG}(S)$ and characterization of $\mathcal{C}$-irreducibility by
  $\#\max_{\le_S} \mathrm{FG}(S) = 1$.

## Source correspondence

Corresponds to `fundamental_gaps.tex`, Section 5:
- `\label{prop:characterizationSminusX}`: `isCSemigroup_sdiff_iff`, `isCSemigroup_sdiff_iff_add`
- `\label{semig_from_gaps1}`: `alg2Check`, `alg2Check_eq_true_iff`
- `\label{cadena_ascendente}`: `chain_isCSemigroup_and_mem_minGens`
- `\label{semig_from_gaps2}`: `alg3RemoveList`, `alg3Valid`, `alg3Valid_eq_some_iff`
- Special-gap maximality proposition: `mem_specialGapSet_of_mem_maximalsRelLe_sdiff`,
  `isMaximal_with_gaps_superset_iff_specialGapSet_subset`
- `\label{X_determine}`: `DeterminesGaps`, `exists_determinesGaps_iff`
- Fundamental-gap determination lemma: `determinesGaps_iff_fundamentalGapSet_subset`,
  `determinesGaps_fundamentalGapSet`
- `\label{l:SGandFG}`: `specialGapSet_eq_maximalsRelLe_fundamentalGapSet`,
  `specialGaps_eq_filter_fundamentalGaps`
- Irreducibility corollary: `isIrreduciblePF_iff_encard_maximalsRelLe_fundamentalGapSet_eq_one`,
  `isIrreduciblePF_iff_card_filter_fundamentalGaps_eq_one`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_05044

@[expose] public section

/-! ### Radical closure $D(X)$ -/

/-- The radical closure $D(X) = \{\mathbf{a} \in \mathcal{C} \mid \exists n > 0,\
n\mathbf{a} \in X\}$. -/
def radicalClosure {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (X : Set (Fin p → ℕ)) :
    Set (Fin p → ℕ) :=
  {a ∈ C | ∃ n : ℕ, 0 < n ∧ n • a ∈ X}

/-- Membership characterization for `radicalClosure`. -/
lemma mem_radicalClosure_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} {X : Set (Fin p → ℕ)}
    {a : Fin p → ℕ} :
    a ∈ radicalClosure C X ↔ a ∈ C ∧ ∃ n : ℕ, 0 < n ∧ n • a ∈ X :=
  Iff.rfl

/-- Any subset `X ⊆ C` is contained in its radical closure `radicalClosure C X`. -/
lemma subset_radicalClosure {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} {X : Set (Fin p → ℕ)}
    (hX : X ⊆ (C : Set (Fin p → ℕ))) :
    X ⊆ radicalClosure C X :=
  fun x hx ↦ ⟨hX hx, 1, Nat.one_pos, by rw [one_nsmul]; exact hx⟩

/-- Monotonicity of `radicalClosure` in the set argument. -/
lemma radicalClosure_mono {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) {X Y : Set (Fin p → ℕ)}
    (hXY : X ⊆ Y) :
    radicalClosure C X ⊆ radicalClosure C Y :=
  fun _ ⟨haC, n, hn, hna⟩ ↦ ⟨haC, n, hn, hXY hna⟩

/-- Idempotence of `radicalClosure`. -/
lemma radicalClosure_idem {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (X : Set (Fin p → ℕ)) :
    radicalClosure C (radicalClosure C X) = radicalClosure C X := by
  refine Set.Subset.antisymm ?_ (subset_radicalClosure fun _ hx ↦ hx.1)
  rintro a ⟨haC, n, hn, _, m, hm, hma⟩
  refine ⟨haC, m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_nsmul']
  exact hma

/-- The radical closure of any finite set is finite. -/
theorem radicalClosure_finite {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (X : Set (Fin p → ℕ))
    (hX : X.Finite) :
    (radicalClosure C X).Finite := by
  classical
  let bound : ℕ := hX.toFinset.sup fun x ↦ ∑ i, x i
  let box : Finset (Fin p → ℕ) := Fintype.piFinset fun _ : Fin p ↦ Finset.range (bound + 1)
  refine box.finite_toSet.subset fun a ha ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  obtain ⟨_, n, hn, hna⟩ := mem_radicalClosure_iff.mp ha
  have hmem : n • a ∈ hX.toFinset := hX.mem_toFinset.mpr hna
  have hsum : ∑ j, (n • a) j ≤ bound := Finset.le_sup (f := fun x ↦ ∑ j, x j) hmem
  intro i
  rw [Finset.mem_range, Nat.lt_succ_iff]
  have hi : (n • a) i ≤ ∑ j, (n • a) j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hmul : a i ≤ n * a i := Nat.le_mul_of_pos_left (a i) hn
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  exact le_trans hmul (le_trans hi hsum)

/-- The finite set version of `radicalClosure` for a `Finset`. -/
noncomputable def radicalClosureFinset {p : ℕ} (C : AddSubmonoid (Fin p → ℕ))
    (X : Finset (Fin p → ℕ)) : Finset (Fin p → ℕ) :=
  (radicalClosure_finite C (X : Set (Fin p → ℕ)) X.finite_toSet).toFinset

/-- Membership in `radicalClosureFinset`. -/
@[simp]
lemma mem_radicalClosureFinset_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    {X : Finset (Fin p → ℕ)} {a : Fin p → ℕ} :
    a ∈ radicalClosureFinset C X ↔ a ∈ radicalClosure C (X : Set (Fin p → ℕ)) :=
  (radicalClosure_finite C (X : Set (Fin p → ℕ)) X.finite_toSet).mem_toFinset

/-- Coercion of `radicalClosureFinset C X` to a set equals `radicalClosure C X`. -/
lemma coe_radicalClosureFinset {p : ℕ} (C : AddSubmonoid (Fin p → ℕ))
    (X : Finset (Fin p → ℕ)) :
    (radicalClosureFinset C X : Set (Fin p → ℕ)) = radicalClosure C (X : Set (Fin p → ℕ)) :=
  (radicalClosure_finite C (X : Set (Fin p → ℕ)) X.finite_toSet).coe_toFinset

/-! ### Characterization of $\mathcal{C} \setminus X$ and Algorithm 2 -/

/-- Characterization of when $\mathcal{C} \setminus X$ is a $\mathcal{C}$-semigroup for a finite
subset $X \subseteq \mathcal{C} \setminus \{0\}$. -/
theorem isCSemigroup_sdiff_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} (hC : IsIntegerCone C)
    {X : Finset (Fin p → ℕ)} (hX : (X : Set (Fin p → ℕ)) ⊆ (C : Set (Fin p → ℕ)) \ {0}) :
    (∃ S : AddSubmonoid (Fin p → ℕ),
      (S : Set (Fin p → ℕ)) = (C : Set (Fin p → ℕ)) \ (X : Set (Fin p → ℕ)) ∧
        IsCSemigroup C S) ↔
      ∀ x ∈ X, ∀ s ∈ (C : Set (Fin p → ℕ)) \ (X : Set (Fin p → ℕ)),
        relLe (C : Set (Fin p → ℕ)) s x → natVecSub x s ∈ X := by
  constructor
  · rintro ⟨S, hSeq, _⟩ x hxX s hs hrel
    obtain ⟨y, hyC, hxy⟩ := relLe_iff.mp hrel
    have hy_eq : natVecSub x s = y := natVecSub_eq_of_add_eq hxy
    rw [hy_eq]
    by_contra hyX
    have hsS : s ∈ S := SetLike.mem_coe.mp (hSeq.symm ▸ hs)
    have hyS : y ∈ S := SetLike.mem_coe.mp (hSeq.symm ▸ ⟨hyC, hyX⟩)
    have hxS : x ∈ S := hxy ▸ add_mem hsS hyS
    have hx_diff : x ∈ (C : Set (Fin p → ℕ)) \ (X : Set (Fin p → ℕ)) :=
      hSeq ▸ SetLike.mem_coe.mpr hxS
    exact hx_diff.2 (Finset.mem_coe.mpr hxX)
  · intro hclosed
    let S : AddSubmonoid (Fin p → ℕ) :=
      { carrier := (C : Set (Fin p → ℕ)) \ (X : Set (Fin p → ℕ))
        zero_mem' := ⟨zero_mem C, fun h0 ↦ (hX h0).2 rfl⟩
        add_mem' := fun {a b} ha hb ↦ by
          refine ⟨add_mem ha.1 hb.1, fun hab ↦ ?_⟩
          have hsub : natVecSub (a + b) a ∈ X :=
            hclosed (a + b) (Finset.mem_coe.mp hab) a ha (relLe_iff.mpr ⟨b, hb.1, rfl⟩)
          rw [natVecSub_eq_of_add_eq rfl] at hsub
          exact hb.2 (Finset.mem_coe.mpr hsub) }
    refine ⟨S, rfl, ⟨hC, fun _ hx ↦ hx.1, ?_⟩⟩
    exact X.finite_toSet.subset fun _ ⟨hxC, hxS⟩ ↦ by_contra fun hn ↦ hxS ⟨hxC, hn⟩

/-- Subtraction-free form of `isCSemigroup_sdiff_iff`. -/
theorem isCSemigroup_sdiff_iff_add {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} (hC : IsIntegerCone C)
    {X : Finset (Fin p → ℕ)} (hX : (X : Set (Fin p → ℕ)) ⊆ (C : Set (Fin p → ℕ)) \ {0}) :
    (∃ S : AddSubmonoid (Fin p → ℕ),
      (S : Set (Fin p → ℕ)) = (C : Set (Fin p → ℕ)) \ (X : Set (Fin p → ℕ)) ∧
        IsCSemigroup C S) ↔
      ∀ x ∈ X, ∀ s ∈ (C : Set (Fin p → ℕ)) \ (X : Set (Fin p → ℕ)),
        ∀ y ∈ C, s + y = x → y ∈ X := by
  rw [isCSemigroup_sdiff_iff hC hX]
  constructor
  · intro h x hx s hs y hyC hxy
    have hsub := h x hx s hs (relLe_iff.mpr ⟨y, hyC, hxy⟩)
    rwa [natVecSub_eq_of_add_eq hxy] at hsub
  · intro h x hx s hs hrel
    obtain ⟨y, hyC, hxy⟩ := relLe_iff.mp hrel
    rw [natVecSub_eq_of_add_eq hxy]
    exact h x hx s hs y hyC hxy

/-- If $\mathcal{C} \setminus X$ is a $\mathcal{C}$-semigroup for $X \subseteq \mathcal{C}$, then
$D(X) = X$. -/
theorem radicalClosure_eq_of_isCSemigroup_sdiff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    {X : Set (Fin p → ℕ)} (hX : X ⊆ (C : Set (Fin p → ℕ)))
    (hS : ∃ S : AddSubmonoid (Fin p → ℕ),
      (S : Set (Fin p → ℕ)) = (C : Set (Fin p → ℕ)) \ X ∧ IsCSemigroup C S) :
    radicalClosure C X = X := by
  obtain ⟨S, hSeq, _⟩ := hS
  refine Set.Subset.antisymm (fun a ha ↦ ?_) (subset_radicalClosure hX)
  obtain ⟨haC, n, _, hna⟩ := mem_radicalClosure_iff.mp ha
  by_contra haX
  have haS : a ∈ S := SetLike.mem_coe.mp (hSeq.symm ▸ ⟨haC, haX⟩)
  have hnaS : n • a ∈ S := S.nsmul_mem haS n
  have hna_diff : n • a ∈ (C : Set (Fin p → ℕ)) \ X := hSeq ▸ SetLike.mem_coe.mpr hnaS
  exact hna_diff.2 hna

/-- Decidable Boolean check (Algorithm 2) testing whether $\mathcal{C} \setminus X$ is a
$\mathcal{C}$-semigroup by verifying $D(X) = X$ and closure under subtraction in the coordinate
box beneath each $\mathbf{x} \in X$. -/
noncomputable def alg2Check {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (X : Finset (Fin p → ℕ)) :
    Bool := by
  classical
  let box : (Fin p → ℕ) → Finset (Fin p → ℕ) :=
    fun x ↦ Fintype.piFinset fun i ↦ Finset.range (x i + 1)
  exact decide (radicalClosureFinset C X = X) &&
    decide (∀ x ∈ X, ∀ s ∈ (box x).filter fun s ↦
      s ∈ C ∧ s ∉ X ∧ relLe (C : Set (Fin p → ℕ)) s x, natVecSub x s ∈ X)

/-- Correctness of `alg2Check` for any integer cone `C` and finite $X \subseteq \mathcal{C}
\setminus \{0\}$. -/
theorem alg2Check_eq_true_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} (hC : IsIntegerCone C)
    {X : Finset (Fin p → ℕ)} (hX : (X : Set (Fin p → ℕ)) ⊆ (C : Set (Fin p → ℕ)) \ {0}) :
    alg2Check C X = true ↔
      ∃ S : AddSubmonoid (Fin p → ℕ),
        (S : Set (Fin p → ℕ)) = (C : Set (Fin p → ℕ)) \ (X : Set (Fin p → ℕ)) ∧
          IsCSemigroup C S := by
  classical
  dsimp only [alg2Check]
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, isCSemigroup_sdiff_iff hC hX]
  constructor
  · rintro ⟨_, hbox⟩ x hx s hs hrel
    have hsle : s ≤ x := le_of_relLe hrel
    have hs_box : s ∈ Fintype.piFinset fun i : Fin p ↦ Finset.range (x i + 1) := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact hsle i
    exact hbox x hx s (Finset.mem_filter.mpr ⟨hs_box, hs.1, hs.2, hrel⟩)
  · intro h
    refine ⟨?_, fun x hx s hs ↦ ?_⟩
    · have hS := (isCSemigroup_sdiff_iff hC hX).mpr h
      have hrad := radicalClosure_eq_of_isCSemigroup_sdiff (fun z hz ↦ (hX hz).1) hS
      ext a
      rw [mem_radicalClosureFinset_iff, hrad, Finset.mem_coe]
    · obtain ⟨_, hsC, hsX, hrel⟩ := Finset.mem_filter.mp hs
      exact h x hx s ⟨hsC, hsX⟩ hrel

/-! ### Descending generator-removal chain and Algorithm 3 -/

end

private lemma exists_add_of_mem_closure_ne_zero {p : ℕ} {T : Set (Fin p → ℕ)}
    {y : Fin p → ℕ} (hy : y ∈ AddSubmonoid.closure T) (hy0 : y ≠ 0) :
    ∃ t ∈ T, ∃ r ∈ AddSubmonoid.closure T, t + r = y := by
  induction hy using AddSubmonoid.closure_induction with
  | mem t ht => exact ⟨t, ht, 0, zero_mem _, add_zero t⟩
  | zero => exact (hy0 rfl).elim
  | add a b ha hb iha ihb =>
    by_cases ha0 : a = 0
    · subst ha0
      rw [zero_add] at hy0 ⊢
      exact ihb hy0
    · obtain ⟨t, ht, r, hr, htr⟩ := iha ha0
      exact ⟨t, ht, r + b, add_mem hr hb, by rw [← add_assoc, htr]⟩

private lemma exists_two_add_three_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ a b : ℕ, 2 * a + 3 * b = n := by
  by_cases heven : n % 2 = 0
  · exact ⟨n / 2, 0, by omega⟩
  · exact ⟨(n - 3) / 2, 1, by omega⟩

@[expose] public section

/-- Removing a minimal generator from a finitely generated submonoid of $\mathbb{N}^p$ yields a
finitely generated submonoid. -/
theorem removeMinGen_fg {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {x : Fin p → ℕ} (hx : x ∈ minGens S hS) :
    (removeMinGen S hS x hx).FG := by
  classical
  let Λ : Finset (Fin p → ℕ) := minGens S hS
  let B : Finset (Fin p → ℕ) :=
    (Λ.erase x) ∪ {2 • x, 3 • x} ∪ ((Λ.erase x).image fun g ↦ x + g)
  have hxS : x ∈ S := ((mem_minGens_iff hS).mp hx).1
  have hx0 : x ≠ 0 := zero_notMem_minGens hS |> fun h0 hx_eq ↦ h0 (hx_eq ▸ hx)
  have hB_sub : (B : Set (Fin p → ℕ)) ⊆ removeMinGen S hS x hx := by
    intro y hy
    rw [SetLike.mem_coe, mem_removeMinGen_iff]
    simp only [B, Finset.coe_union, Finset.coe_erase, Finset.coe_insert, Finset.coe_singleton,
      Finset.coe_image, Set.mem_union, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff,
      Set.mem_insert_iff, Set.mem_image] at hy
    rcases hy with (⟨hyΛ, hyx⟩ | rfl | rfl) | ⟨g, ⟨hgΛ, _⟩, rfl⟩
    · exact ⟨minGens_subset hS (Finset.mem_coe.mpr hyΛ), hyx⟩
    · refine ⟨S.nsmul_mem hxS 2, fun h2 ↦ hx0 ?_⟩
      rw [two_nsmul] at h2
      exact add_left_cancel (h2.trans (add_zero x).symm)
    · refine ⟨S.nsmul_mem hxS 3, fun h3 ↦ hx0 ?_⟩
      have h3' : x + 2 • x = x + 0 := by
        conv_lhs => arg 1; rw [← one_nsmul x]
        rw [← add_nsmul, add_zero]
        simpa [one_nsmul] using h3
      have h20 : 2 • x = 0 := add_left_cancel h3'
      rw [two_nsmul, add_eq_zero] at h20
      exact h20.1
    · have hgS : g ∈ S := minGens_subset hS (Finset.mem_coe.mpr hgΛ)
      have hg0 : g ≠ 0 := fun h0 ↦ zero_notMem_minGens hS (h0 ▸ hgΛ)
      exact ⟨add_mem hxS hgS, fun hxg ↦ hg0 (add_left_cancel (hxg.trans (add_zero x).symm))⟩
  refine AddSubmonoid.isAddFG_iff.mpr ⟨B, le_antisymm (AddSubmonoid.closure_le.mpr hB_sub) ?_⟩
  intro y hy
  obtain ⟨hyS, hyx⟩ := mem_removeMinGen_iff.mp hy
  rw [← closure_minGens hS] at hyS
  obtain ⟨c, _, hcsum⟩ := AddSubmonoid.mem_closure_finset.mp hyS
  let r : Fin p → ℕ := ∑ g ∈ Λ.erase x, c g • g
  have hr_cl : r ∈ AddSubmonoid.closure ((Λ.erase x : Finset (Fin p → ℕ)) : Set (Fin p → ℕ)) :=
    AddSubmonoid.sum_mem _ fun g hg ↦
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Finset.mem_coe.mpr hg)) (c g)
  have hsub_erase : AddSubmonoid.closure ((Λ.erase x : Finset (Fin p → ℕ)) : Set (Fin p → ℕ)) ≤
      AddSubmonoid.closure (B : Set (Fin p → ℕ)) :=
    AddSubmonoid.closure_mono fun g hg ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_coe.mp hg)))
  have hy_decomp : c x • x + r = y := by
    rw [← hcsum]
    exact Finset.add_sum_erase Λ (fun g ↦ c g • g) hx
  rw [← hy_decomp]
  by_cases hcx0 : c x = 0
  · simp only [hcx0, zero_smul, zero_add]
    exact hsub_erase hr_cl
  · by_cases hcx1 : c x = 1
    · simp only [hcx1, one_nsmul] at hy_decomp ⊢
      have hr0 : r ≠ 0 := by
        intro hr0
        rw [hr0, add_zero] at hy_decomp
        exact hyx hy_decomp.symm
      obtain ⟨g, hg, r', hr', hgr⟩ := exists_add_of_mem_closure_ne_zero hr_cl hr0
      have hxg_B : x + g ∈ AddSubmonoid.closure (B : Set (Fin p → ℕ)) :=
        AddSubmonoid.subset_closure (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hg))))
      rw [← hgr, ← add_assoc]
      exact add_mem hxg_B (hsub_erase hr')
    · have hge2 : 2 ≤ c x := by omega
      obtain ⟨a, b, hab⟩ := exists_two_add_three_eq hge2
      have h2B : 2 • x ∈ AddSubmonoid.closure (B : Set (Fin p → ℕ)) :=
        AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_insert_self _ _))))
      have h3B : 3 • x ∈ AddSubmonoid.closure (B : Set (Fin p → ℕ)) :=
        AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      have hcx_B : c x • x ∈ AddSubmonoid.closure (B : Set (Fin p → ℕ)) := by
        rw [← hab, add_nsmul, mul_nsmul, mul_nsmul]
        exact add_mem (AddSubmonoid.nsmul_mem _ h2B a) (AddSubmonoid.nsmul_mem _ h3B b)
      exact add_mem hcx_B (hsub_erase hr_cl)

/-- The complement $\mathcal{C} \setminus \mathrm{set}(xs)$ obtained by removing a list `xs` from
`C`. -/
def removeList {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (xs : List (Fin p → ℕ)) :
    Set (Fin p → ℕ) :=
  (C : Set (Fin p → ℕ)) \ (xs.toFinset : Set (Fin p → ℕ))

/-- Definitional unfolding of `removeList`. -/
lemma removeList_def {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (xs : List (Fin p → ℕ)) :
    removeList C xs = (C : Set (Fin p → ℕ)) \ (xs.toFinset : Set (Fin p → ℕ)) :=
  rfl

/-- Membership characterization for `removeList`. -/
lemma mem_removeList_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} {xs : List (Fin p → ℕ)}
    {y : Fin p → ℕ} :
    y ∈ removeList C xs ↔ y ∈ C ∧ y ∉ xs := by
  simp [removeList_def]

end

private lemma list_pairwise_lt_getElem {p : ℕ} {m : MonomialOrder (Fin p)}
    {xs : List (Fin p → ℕ)} (hsort : xs.Pairwise (fun a b ↦ ordSyn m a < ordSyn m b))
    {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length) (hij : i < j) :
    ordSyn m xs[i] < ordSyn m xs[j] :=
  (List.pairwise_iff_getElem.mp hsort) i j hi hj hij

private lemma prefix_submonoid_and_minGen {p : ℕ} {S₀ : AddSubmonoid (Fin p → ℕ)}
    (hS₀ : S₀.FG) (m : MonomialOrder (Fin p)) {xs : List (Fin p → ℕ)}
    (hxs₀ : ∀ x ∈ xs, x ∈ S₀)
    (hsort : xs.Pairwise (fun a b ↦ ordSyn m a < ordSyn m b))
    {S_t : AddSubmonoid (Fin p → ℕ)}
    (hSt : (S_t : Set (Fin p → ℕ)) = (S₀ : Set (Fin p → ℕ)) \ (xs.toFinset : Set (Fin p → ℕ)))
    {k : ℕ} (hk : k ≤ xs.length) :
    ∃ (S_k : AddSubmonoid (Fin p → ℕ)) (hS_k : S_k.FG),
      (S_k : Set (Fin p → ℕ)) = removeList S₀ (xs.take k) ∧
      (∀ hk_lt : k < xs.length,
        ∃ hx : xs[k] ∈ minGens S_k hS_k,
          (removeMinGen S_k hS_k xs[k] hx : Set (Fin p → ℕ)) =
            removeList S₀ (xs.take (k + 1))) := by
  have htake_mem : ∀ {z : Fin p → ℕ}, z ∈ xs.take k →
      ∃ i : ℕ, ∃ hi : i < xs.length, i < k ∧ xs[i] = z := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := List.mem_iff_getElem.mp hz
    have hi_k : i < k := lt_of_lt_of_le hi (List.length_take_le k xs)
    have hi_len : i < xs.length := lt_of_lt_of_le hi_k hk
    exact ⟨i, hi_len, hi_k, by simpa using hzi⟩
  have hdrop_mem : ∀ {z : Fin p → ℕ}, z ∈ xs → z ∉ xs.take k →
      ∃ j : ℕ, ∃ hj : j < xs.length, k ≤ j ∧ xs[j] = z := by
    intro z hzx hznt
    obtain ⟨j, hj, hzj⟩ := List.mem_iff_getElem.mp hzx
    refine ⟨j, hj, ?_, hzj⟩
    by_contra! hjk
    exact hznt (List.mem_iff_getElem.mpr ⟨j, by simp [hj, hjk], by simp [hzj]⟩)
  have h0_not : (0 : Fin p → ℕ) ∉ xs := by
    intro h0
    have h0St : (0 : Fin p → ℕ) ∈ (S_t : Set (Fin p → ℕ)) := zero_mem S_t
    rw [hSt] at h0St
    exact h0St.2 (List.mem_toFinset.mpr h0)
  let S_k : AddSubmonoid (Fin p → ℕ) :=
    { carrier := removeList S₀ (xs.take k)
      zero_mem' := by
        rw [mem_removeList_iff]
        exact ⟨zero_mem S₀, fun h0 ↦ h0_not (List.mem_of_mem_take h0)⟩
      add_mem' := fun {a b} ha hb ↦ by
        rw [mem_removeList_iff] at ha hb ⊢
        refine ⟨add_mem ha.1 hb.1, fun hab ↦ ?_⟩
        obtain ⟨i, hi, hik, hxi⟩ := htake_mem hab
        have ha0 : a ≠ 0 := by
          intro h0
          rw [h0, zero_add] at hab
          exact hb.2 hab
        have hb0 : b ≠ 0 := by
          intro h0
          rw [h0, add_zero] at hab
          exact ha.2 hab
        have hlt_a : ordSyn m a < ordSyn m xs[i] := by
          rw [hxi, map_add]
          exact lt_add_of_pos_right _ ((zero_lt_ordSyn_iff m b).mpr hb0)
        have hlt_b : ordSyn m b < ordSyn m xs[i] := by
          rw [hxi, map_add]
          exact lt_add_of_pos_left _ ((zero_lt_ordSyn_iff m a).mpr ha0)
        have ha_not : a ∉ xs := by
          intro hax
          obtain ⟨j, hj, hkj, hxj⟩ := hdrop_mem hax ha.2
          have hord := list_pairwise_lt_getElem hsort hi hj (lt_of_lt_of_le hik hkj)
          rw [hxj] at hord
          exact not_lt_of_gt hord hlt_a
        have hb_not : b ∉ xs := by
          intro hbx
          obtain ⟨j, hj, hkj, hxj⟩ := hdrop_mem hbx hb.2
          have hord := list_pairwise_lt_getElem hsort hi hj (lt_of_lt_of_le hik hkj)
          rw [hxj] at hord
          exact not_lt_of_gt hord hlt_b
        have haSt : a ∈ S_t := SetLike.mem_coe.mp (hSt.symm ▸ ⟨ha.1, by simpa using ha_not⟩)
        have hbSt : b ∈ S_t := SetLike.mem_coe.mp (hSt.symm ▸ ⟨hb.1, by simpa using hb_not⟩)
        have habSt : a + b ∈ (S_t : Set (Fin p → ℕ)) := add_mem haSt hbSt
        rw [hSt] at habSt
        exact habSt.2 (List.mem_toFinset.mpr (hxi ▸ List.getElem_mem hi)) }
  have hSk_fg : S_k.FG := by
    rcases eq_or_ne k 0 with rfl | hk0
    · have hSk_eq : S_k = S₀ := by
        ext y
        change y ∈ removeList S₀ (xs.take 0) ↔ y ∈ S₀
        simp [mem_removeList_iff]
      exact hSk_eq ▸ hS₀
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hle : k' ≤ xs.length := Nat.le_of_succ_le hk
      have hlt : k' < xs.length := hk
      have hrec : ∃ (S_prev : AddSubmonoid (Fin p → ℕ)) (hprev : S_prev.FG),
          (S_prev : Set (Fin p → ℕ)) = removeList S₀ (xs.take k') ∧
          ∀ hk_lt : k' < xs.length,
            ∃ hx : xs[k'] ∈ minGens S_prev hprev,
              (removeMinGen S_prev hprev xs[k'] hx : Set (Fin p → ℕ)) =
                removeList S₀ (xs.take (k' + 1)) := by
        clear htake_mem hdrop_mem S_k
        exact prefix_submonoid_and_minGen hS₀ m hxs₀ hsort hSt hle
      obtain ⟨S_prev, hprev, _, hstep⟩ := hrec
      obtain ⟨hx, heq⟩ := hstep hlt
      have hSk_eq : S_k = removeMinGen S_prev hprev xs[k'] hx :=
        SetLike.coe_injective heq.symm
      exact hSk_eq ▸ removeMinGen_fg hprev hx
  refine ⟨S_k, hSk_fg, rfl, fun hk_lt ↦ ?_⟩
  have hxk_mem : xs[k] ∈ minGens S_k hSk_fg := by
    rw [mem_minGens_iff]
    refine ⟨?_, fun h0 ↦ h0_not (h0 ▸ List.getElem_mem hk_lt), fun a ha b hb hab ↦ ?_⟩
    · change xs[k] ∈ removeList S₀ (xs.take k)
      rw [mem_removeList_iff]
      refine ⟨hxs₀ _ (List.getElem_mem hk_lt), fun hmem ↦ ?_⟩
      obtain ⟨i, hi, hik, hxi⟩ := htake_mem hmem
      have hord := list_pairwise_lt_getElem hsort hi hk_lt hik
      rw [hxi] at hord
      exact (lt_irrefl _) hord
    · by_contra! hne
      rcases hne with ⟨ha0, hb0⟩
      change a ∈ removeList S₀ (xs.take k) at ha
      change b ∈ removeList S₀ (xs.take k) at hb
      rw [mem_removeList_iff] at ha hb
      have hlt_a : ordSyn m a < ordSyn m xs[k] := by
        rw [← hab, map_add]
        exact lt_add_of_pos_right _ ((zero_lt_ordSyn_iff m b).mpr hb0)
      have hlt_b : ordSyn m b < ordSyn m xs[k] := by
        rw [← hab, map_add]
        exact lt_add_of_pos_left _ ((zero_lt_ordSyn_iff m a).mpr ha0)
      have ha_not : a ∉ xs := by
        intro hax
        obtain ⟨j, hj, hkj, hxj⟩ := hdrop_mem hax ha.2
        rcases eq_or_lt_of_le hkj with rfl | hlt_kj
        · rw [hxj] at hlt_a
          exact (lt_irrefl _) hlt_a
        · have hord := list_pairwise_lt_getElem hsort hk_lt hj hlt_kj
          rw [hxj] at hord
          exact not_lt_of_gt hord hlt_a
      have hb_not : b ∉ xs := by
        intro hbx
        obtain ⟨j, hj, hkj, hxj⟩ := hdrop_mem hbx hb.2
        rcases eq_or_lt_of_le hkj with rfl | hlt_kj
        · rw [hxj] at hlt_b
          exact (lt_irrefl _) hlt_b
        · have hord := list_pairwise_lt_getElem hsort hk_lt hj hlt_kj
          rw [hxj] at hord
          exact not_lt_of_gt hord hlt_b
      have haSt : a ∈ S_t := SetLike.mem_coe.mp (hSt.symm ▸ ⟨ha.1, by simpa using ha_not⟩)
      have hbSt : b ∈ S_t := SetLike.mem_coe.mp (hSt.symm ▸ ⟨hb.1, by simpa using hb_not⟩)
      have habSt : a + b ∈ (S_t : Set (Fin p → ℕ)) := add_mem haSt hbSt
      rw [hSt] at habSt
      exact habSt.2 (List.mem_toFinset.mpr (hab ▸ List.getElem_mem hk_lt))
  refine ⟨hxk_mem, ?_⟩
  ext y
  rw [coe_removeMinGen, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
  change y ∈ removeList S₀ (xs.take k) ∧ y ≠ xs[k] ↔ y ∈ removeList S₀ (xs.take (k + 1))
  rw [mem_removeList_iff, mem_removeList_iff, List.take_add_one, List.getElem?_eq_getElem hk_lt]
  simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or]
  tauto
termination_by k

@[expose] public section

/-- **Ascending/descending chain lemma**: if $\mathcal{C} \setminus \mathrm{set}(xs)$ is a
$\mathcal{C}$-semigroup for a strictly $\preceq$-increasing list `xs` in $\mathcal{C}$, then every
prefix removal `removeList C (xs.take k)` is a $\mathcal{C}$-semigroup `S_k`, and at each step
`k < xs.length`, `xs[k]` is a minimal generator of `S_k` whose removal produces `S_{k+1}`. -/
theorem chain_isCSemigroup_and_mem_minGens {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerCone C) (m : MonomialOrder (Fin p)) {xs : List (Fin p → ℕ)}
    (hxsC : ∀ x ∈ xs, x ∈ C)
    (hsort : xs.Pairwise (fun a b ↦ ordSyn m a < ordSyn m b))
    (hSt : ∃ S_t : AddSubmonoid (Fin p → ℕ),
      (S_t : Set (Fin p → ℕ)) = (C : Set (Fin p → ℕ)) \ (xs.toFinset : Set (Fin p → ℕ)) ∧
        IsCSemigroup C S_t) :
    ∀ k ≤ xs.length,
      ∃ (S_k : AddSubmonoid (Fin p → ℕ)) (hS_k : IsCSemigroup C S_k),
        (S_k : Set (Fin p → ℕ)) = removeList C (xs.take k) ∧
        ∀ hk : k < xs.length,
          ∃ hx : xs[k] ∈ minGens S_k hS_k.fg,
            (removeMinGen S_k hS_k.fg xs[k] hx : Set (Fin p → ℕ)) =
              removeList C (xs.take (k + 1)) ∧
            ∀ S_next : AddSubmonoid (Fin p → ℕ),
              (S_next : Set (Fin p → ℕ)) = removeList C (xs.take (k + 1)) →
                S_next = removeMinGen S_k hS_k.fg xs[k] hx := by
  obtain ⟨S_t, hSt_eq, hStC⟩ := hSt
  intro k hk
  obtain ⟨S_k, hSk_fg, hSk_eq, hstep⟩ :=
    prefix_submonoid_and_minGen hC.fg m hxsC hsort hSt_eq hk
  have hSk_between : S_t ≤ S_k ∧ S_k ≤ C := by
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have hySt : y ∈ (C : Set (Fin p → ℕ)) \ (xs.toFinset : Set (Fin p → ℕ)) :=
        hSt_eq ▸ SetLike.mem_coe.mpr hy
      have hy_not : y ∉ xs.take k := fun h ↦ hySt.2 (List.mem_toFinset.mpr (List.mem_of_mem_take h))
      exact SetLike.mem_coe.mp (hSk_eq.symm ▸ mem_removeList_iff.mpr ⟨hySt.1, hy_not⟩)
    · have hySk : y ∈ removeList C (xs.take k) := hSk_eq ▸ SetLike.mem_coe.mpr hy
      exact (mem_removeList_iff.mp hySk).1
  have hSk_C : IsCSemigroup C S_k := IsCSemigroup.of_between hStC hSk_between.1 hSk_between.2
  refine ⟨S_k, hSk_C, hSk_eq, fun hk_lt ↦ ?_⟩
  obtain ⟨hx_fg, hrem_eq⟩ := hstep hk_lt
  refine ⟨hx_fg, hrem_eq, fun S_next hSnext_eq ↦ ?_⟩
  exact SetLike.coe_injective (hSnext_eq.trans hrem_eq.symm)

/-- Recursive step of Algorithm 3: starting from a minimal generating set `Λ` and a list `xs`,
successively verify `x ∈ Λ` and update `Λ` to the minimal generating set of `⟨Λ⟩ \ {x}`. -/
noncomputable def alg3RemoveList {p : ℕ} :
    Finset (Fin p → ℕ) → List (Fin p → ℕ) → Option (Finset (Fin p → ℕ))
  | Λ, [] => some Λ
  | Λ, x :: xs =>
    let S : AddSubmonoid (Fin p → ℕ) := AddSubmonoid.closure (Λ : Set (Fin p → ℕ))
    have hS : S.FG := AddSubmonoid.isAddFG_iff.mpr ⟨Λ, rfl⟩
    if x ∈ Λ then
      if hmin : x ∈ minGens S hS then
        alg3RemoveList (minGens (removeMinGen S hS x hmin) (removeMinGen_fg hS hmin)) xs
      else none
    else none

/-- Algorithm 3 validator returning `some Λ` when iteratively removing `xs` from `minGens C`
succeeds with minimal generating set `Λ`. -/
noncomputable def alg3Valid {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (hC : IsIntegerCone C)
    (xs : List (Fin p → ℕ)) : Option (Finset (Fin p → ℕ)) :=
  alg3RemoveList (minGens C hC.fg) xs

end

private lemma minGens_congr {p : ℕ} {S₁ S₂ : AddSubmonoid (Fin p → ℕ)} (h : S₁ = S₂)
    (h₁ : S₁.FG) (h₂ : S₂.FG) :
    minGens S₁ h₁ = minGens S₂ h₂ := by
  subst h
  rfl

private lemma alg3RemoveList_eq_some_iff {p : ℕ} (m : MonomialOrder (Fin p)) :
    ∀ (xs : List (Fin p → ℕ)) (S₀ : AddSubmonoid (Fin p → ℕ)) (hS₀ : S₀.FG),
      (∀ x ∈ xs, x ∈ S₀) →
      xs.Pairwise (fun a b ↦ ordSyn m a < ordSyn m b) →
      ∀ (Λ : Finset (Fin p → ℕ)),
        alg3RemoveList (minGens S₀ hS₀) xs = some Λ ↔
          ∃ (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG),
            (S : Set (Fin p → ℕ)) = (S₀ : Set (Fin p → ℕ)) \ (xs.toFinset : Set (Fin p → ℕ)) ∧
              Λ = minGens S hS
  | [], S₀, hS₀, _, _, Λ => by
    simp only [alg3RemoveList, Option.some.injEq, List.toFinset_nil, Finset.coe_empty,
      Set.sdiff_empty]
    constructor
    · rintro rfl
      exact ⟨S₀, hS₀, rfl, rfl⟩
    · rintro ⟨S, hS, hSeq, rfl⟩
      have heq : S = S₀ := SetLike.coe_injective hSeq
      exact minGens_congr heq.symm hS₀ hS
  | x :: rest, S₀, hS₀, hxs₀, hsort, Λ => by
    have hx_not_rest : x ∉ rest := by
      intro hmem
      have hlt := (List.pairwise_cons.mp hsort).1 x hmem
      exact (lt_irrefl _) hlt
    have hsort_rest : rest.Pairwise (fun a b ↦ ordSyn m a < ordSyn m b) :=
      (List.pairwise_cons.mp hsort).2
    let S_cl : AddSubmonoid (Fin p → ℕ) :=
      AddSubmonoid.closure ((minGens S₀ hS₀ : Finset (Fin p → ℕ)) : Set (Fin p → ℕ))
    have hS_cl : S_cl.FG := AddSubmonoid.isAddFG_iff.mpr ⟨minGens S₀ hS₀, rfl⟩
    have hS_cl_eq : S_cl = S₀ := closure_minGens hS₀
    have hmin_eq : minGens S_cl hS_cl = minGens S₀ hS₀ := minGens_congr hS_cl_eq hS_cl hS₀
    constructor
    · intro halg
      dsimp only [alg3RemoveList] at halg
      split_ifs at halg with hxΛ hmin
      · let S₁ : AddSubmonoid (Fin p → ℕ) := removeMinGen S_cl hS_cl x hmin
        have hS₁ : S₁.FG := removeMinGen_fg hS_cl hmin
        have hrest₁ : ∀ y ∈ rest, y ∈ S₁ := by
          intro y hy
          rw [mem_removeMinGen_iff, hS_cl_eq]
          exact ⟨hxs₀ y (List.mem_cons_of_mem x hy), fun hyx ↦ hx_not_rest (hyx ▸ hy)⟩
        obtain ⟨S, hS, hSeq, hΛ⟩ :=
          (alg3RemoveList_eq_some_iff m rest S₁ hS₁ hrest₁ hsort_rest Λ).mp halg
        refine ⟨S, hS, ?_, hΛ⟩
        rw [hSeq]
        ext y
        simp only [S₁, coe_removeMinGen, hS_cl_eq, Set.mem_sdiff, SetLike.mem_coe,
          Set.mem_singleton_iff, List.mem_toFinset, List.mem_cons, not_or]
        tauto
    · rintro ⟨S, hS, hSeq, hΛ⟩
      obtain ⟨S_0, hS_0, hS0_eq, hstep⟩ :=
        prefix_submonoid_and_minGen hS₀ m hxs₀ hsort hSeq (Nat.zero_le _)
      have hS0_is : S_0 = S₀ := by
        ext y
        have hy := Set.ext_iff.mp hS0_eq y
        simpa [mem_removeList_iff] using hy
      obtain ⟨hx0, _⟩ := hstep (Nat.zero_lt_succ rest.length)
      have hx_min : x ∈ minGens S₀ hS₀ := minGens_congr hS0_is hS_0 hS₀ ▸ hx0
      have hmin : x ∈ minGens S_cl hS_cl := hmin_eq.symm ▸ hx_min
      let S₁ : AddSubmonoid (Fin p → ℕ) := removeMinGen S_cl hS_cl x hmin
      have hS₁ : S₁.FG := removeMinGen_fg hS_cl hmin
      have hrest₁ : ∀ y ∈ rest, y ∈ S₁ := by
        intro y hy
        rw [mem_removeMinGen_iff, hS_cl_eq]
        exact ⟨hxs₀ y (List.mem_cons_of_mem x hy), fun hyx ↦ hx_not_rest (hyx ▸ hy)⟩
      have hSeq₁ : (S : Set (Fin p → ℕ)) =
          (S₁ : Set (Fin p → ℕ)) \ (rest.toFinset : Set (Fin p → ℕ)) := by
        rw [hSeq]
        ext y
        simp only [S₁, coe_removeMinGen, hS_cl_eq, Set.mem_sdiff, SetLike.mem_coe,
          Set.mem_singleton_iff, List.mem_toFinset, List.mem_cons, not_or]
        tauto
      have ih :=
        (alg3RemoveList_eq_some_iff m rest S₁ hS₁ hrest₁ hsort_rest Λ).mpr ⟨S, hS, hSeq₁, hΛ⟩
      dsimp only [alg3RemoveList]
      split_ifs
      exact ih

@[expose] public section

/-- Correctness of Algorithm 3: for a strictly `ordSyn m`-increasing list `xs` in `C`,
`alg3Valid C hC xs = some Λ` iff $\mathcal{C} \setminus \mathrm{set}(xs)$ is a
$\mathcal{C}$-semigroup `S` with minimal generating set `Λ`. -/
theorem alg3Valid_eq_some_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} (hC : IsIntegerCone C)
    (m : MonomialOrder (Fin p)) {xs : List (Fin p → ℕ)}
    (hxsC : ∀ x ∈ xs, x ∈ C)
    (hsort : xs.Pairwise (fun a b ↦ ordSyn m a < ordSyn m b))
    (Λ : Finset (Fin p → ℕ)) :
    alg3Valid C hC xs = some Λ ↔
      ∃ (S : AddSubmonoid (Fin p → ℕ)) (hS : IsCSemigroup C S),
        (S : Set (Fin p → ℕ)) = (C : Set (Fin p → ℕ)) \ (xs.toFinset : Set (Fin p → ℕ)) ∧
          Λ = minGens S hS.fg := by
  rw [alg3Valid, alg3RemoveList_eq_some_iff m xs C hC.fg hxsC hsort Λ]
  constructor
  · rintro ⟨S, _, hSeq, hΛ⟩
    have hSC : IsCSemigroup C S :=
      ⟨hC, fun _ hy ↦ (hSeq ▸ SetLike.mem_coe.mpr hy).1,
        xs.toFinset.finite_toSet.subset fun _ ⟨hyC, hyS⟩ ↦
          by_contra fun hyn ↦ hyS (SetLike.mem_coe.mp (hSeq.symm ▸ ⟨hyC, hyn⟩))⟩
    exact ⟨S, hSC, hSeq, hΛ⟩
  · rintro ⟨S, hSC, hSeq, hΛ⟩
    exact ⟨S, hSC.fg, hSeq, hΛ⟩

/-! ### Special gaps maximality -/

/-- If `S ≤ T` are `C`-semigroups, every $\le_{\mathcal{C}}$-maximal element of $T \setminus S$ is
a special gap of `S`. -/
theorem mem_specialGapSet_of_mem_maximalsRelLe_sdiff {p : ℕ}
    {C S T : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S) (hT : IsCSemigroup C T)
    (hST : S ≤ T) {x : Fin p → ℕ}
    (hx : x ∈ maximalsRelLe (C : Set (Fin p → ℕ))
      ((T : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ)))) :
    x ∈ specialGapSet C S := by
  obtain ⟨⟨hxT, hxS⟩, hmax⟩ := mem_maximalsRelLe_iff.mp hx
  have hx_gap : x ∈ gapSet C S := mem_gapSet_iff.mpr ⟨hT.le hxT, hxS⟩
  refine mem_specialGapSet_iff.mpr ⟨mem_pseudoFrobeniusSet_iff.mpr ⟨hx_gap, fun s hsS hs0 ↦ ?_⟩, ?_⟩
  · by_contra hxsS
    have hxsT : x + s ∈ T := add_mem hxT (hST hsS)
    have hrel : relLe (C : Set (Fin p → ℕ)) x (x + s) := relLe_iff.mpr ⟨s, hS.le hsS, rfl⟩
    have heq := hmax (x + s) ⟨hxsT, hxsS⟩ hrel
    exact hs0 (add_left_cancel (heq.trans (add_zero x).symm))
  · by_contra h2xS
    have h2xT : 2 • x ∈ T := T.nsmul_mem hxT 2
    have hrel : relLe (C : Set (Fin p → ℕ)) x (2 • x) :=
      relLe_iff.mpr ⟨x, hT.le hxT, (two_nsmul x).symm⟩
    have heq := hmax (2 • x) ⟨h2xT, h2xS⟩ hrel
    have hx0 : x = 0 := by
      rw [two_nsmul] at heq
      exact add_left_cancel (heq.trans (add_zero x).symm)
    exact hxS (hx0 ▸ zero_mem S)

/-- For a $\mathcal{C}$-semigroup `S` and $G \subseteq \mathcal{H}(S)$, `S` is maximal among
$\mathcal{C}$-semigroups containing `S` whose gap set contains `G` iff $\mathrm{SG}(S) \subseteq G$.
-/
theorem isMaximal_with_gaps_superset_iff_specialGapSet_subset {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S)
    {G : Set (Fin p → ℕ)} (hG : G ⊆ gapSet C S) :
    (∀ T : AddSubmonoid (Fin p → ℕ), IsCSemigroup C T → S ≤ T → G ⊆ gapSet C T → T = S) ↔
      specialGapSet C S ⊆ G := by
  constructor
  · intro hmax x hxSG
    by_contra hxG
    let T : AddSubmonoid (Fin p → ℕ) := insertSpecialGap C S x hxSG
    have hT : IsCSemigroup C T := isCSemigroup_insertSpecialGap hS x hxSG
    have hST : S ≤ T := fun _ hy ↦ SetLike.mem_coe.mp (coe_insertSpecialGap C S x hxSG ▸
      Set.mem_insert_of_mem x hy)
    have hGT : G ⊆ gapSet C T := by
      intro g hgG
      have hgH : g ∈ gapSet C S := hG hgG
      refine mem_gapSet_iff.mpr ⟨(mem_gapSet_iff.mp hgH).1, fun hgT ↦ ?_⟩
      have hg_ins : g ∈ insert x (S : Set (Fin p → ℕ)) :=
        coe_insertSpecialGap C S x hxSG ▸ SetLike.mem_coe.mp hgT
      rcases Set.mem_insert_iff.mp hg_ins with rfl | hgS
      · exact hxG hgG
      · exact (mem_gapSet_iff.mp hgH).2 hgS
    have hTS : T = S := hmax T hT hST hGT
    have hxT : x ∈ T := SetLike.mem_coe.mp (coe_insertSpecialGap C S x hxSG ▸
      Set.mem_insert x _)
    exact (mem_gapSet_iff.mp hxSG.1.1).2 (hTS ▸ hxT)
  · intro hSG_G T hT hST hGT
    by_contra hne
    have hex : ∃ y, y ∈ (T : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ)) := by
      by_contra! hall
      apply hne
      exact le_antisymm (fun y hyT ↦ by_contra fun hyS ↦ hall y ⟨hyT, hyS⟩) hST
    have hdiff_fin : ((T : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Finite :=
      hS.finite_gaps.subset fun _ ⟨hyT, hyS⟩ ↦ mem_gapSet_iff.mpr ⟨hT.le hyT, hyS⟩
    obtain ⟨y, hy⟩ := hex
    have hne_fin : hdiff_fin.toFinset.Nonempty := ⟨y, hdiff_fin.mem_toFinset.mpr hy⟩
    obtain ⟨x, _, hxmax⟩ := exists_mem_maximalsRelLe_of_nonempty (C : Set (Fin p → ℕ)) hne_fin
    have hxmax' : x ∈ maximalsRelLe (C : Set (Fin p → ℕ))
        ((T : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))) := by
      simpa [hdiff_fin.coe_toFinset] using hxmax
    have hxSG : x ∈ specialGapSet C S :=
      mem_specialGapSet_of_mem_maximalsRelLe_sdiff hS hT hST hxmax'
    have hxG : x ∈ gapSet C T := hGT (hSG_G hxSG)
    exact (mem_gapSet_iff.mp hxG).2 (mem_maximalsRelLe_iff.mp hxmax').1.1

/-! ### Sets determining $\mathcal{H}(S)$ and fundamental gaps -/

/-- A subset `X` determines $\mathcal{H}(S)$ if `X ⊆ gapSet C S` and `S` is the largest
$\mathcal{C}$-semigroup whose gap set contains `X`. -/
def DeterminesGaps {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (X : Set (Fin p → ℕ)) : Prop :=
  X ⊆ gapSet C S ∧
    ∀ T : AddSubmonoid (Fin p → ℕ), IsCSemigroup C T → X ⊆ gapSet C T → T ≤ S

/-- Definitional unfolding of `DeterminesGaps`. -/
lemma determinesGaps_iff {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (X : Set (Fin p → ℕ)) :
    DeterminesGaps C S X ↔
      X ⊆ gapSet C S ∧
        ∀ T : AddSubmonoid (Fin p → ℕ), IsCSemigroup C T → X ⊆ gapSet C T → T ≤ S :=
  Iff.rfl

end

private lemma mem_closure_insert_iff {p : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    (a y : Fin p → ℕ) :
    y ∈ AddSubmonoid.closure (insert a (S : Set (Fin p → ℕ))) ↔
      ∃ n : ℕ, ∃ s ∈ S, n • a + s = y := by
  let M : AddSubmonoid (Fin p → ℕ) :=
    { carrier := {z | ∃ n : ℕ, ∃ s ∈ S, n • a + s = z}
      zero_mem' := ⟨0, 0, zero_mem S, by simp⟩
      add_mem' := fun ⟨n₁, s₁, hs₁, h₁⟩ ⟨n₂, s₂, hs₂, h₂⟩ ↦
        ⟨n₁ + n₂, s₁ + s₂, add_mem hs₁ hs₂, by
          rw [add_nsmul, ← h₁, ← h₂]
          abel⟩ }
  have hM_eq : AddSubmonoid.closure (insert a (S : Set (Fin p → ℕ))) = M := by
    refine le_antisymm (AddSubmonoid.closure_le.mpr ?_) ?_
    · rintro z (rfl | hzS)
      · exact ⟨1, 0, zero_mem S, by simp⟩
      · exact ⟨0, z, hzS, by simp⟩
    · rintro z ⟨n, s, hsS, rfl⟩
      exact add_mem
        (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_insert a _)) n)
        (AddSubmonoid.subset_closure (Set.mem_insert_of_mem a hsS))
  change y ∈ AddSubmonoid.closure (insert a (S : Set (Fin p → ℕ))) ↔ y ∈ M
  rw [hM_eq]

private lemma determinesGaps_of_eq_sdiff_radicalClosure {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} {X : Set (Fin p → ℕ)}
    (hX : X ⊆ (C : Set (Fin p → ℕ)))
    (hSeq : (S : Set (Fin p → ℕ)) = (C : Set (Fin p → ℕ)) \ radicalClosure C X) :
    DeterminesGaps C S X := by
  refine ⟨fun x hx ↦ mem_gapSet_iff.mpr ⟨hX hx, fun hxS ↦ ?_⟩, fun T hT hXT t htT ↦ ?_⟩
  · have hx_diff : x ∈ (C : Set (Fin p → ℕ)) \ radicalClosure C X :=
      hSeq ▸ SetLike.mem_coe.mpr hxS
    exact hx_diff.2 (subset_radicalClosure hX hx)
  · have htC : t ∈ C := hT.le htT
    have ht_not : t ∉ radicalClosure C X := by
      intro hrad
      obtain ⟨_, n, _, hnt⟩ := mem_radicalClosure_iff.mp hrad
      exact (mem_gapSet_iff.mp (hXT hnt)).2 (T.nsmul_mem htT n)
    exact SetLike.mem_coe.mp (hSeq.symm ▸ ⟨htC, ht_not⟩)

private lemma eq_sdiff_radicalClosure_of_determinesGaps {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S)
    {X : Finset (Fin p → ℕ)} (hDet : DeterminesGaps C S (X : Set (Fin p → ℕ))) :
    (S : Set (Fin p → ℕ)) = (C : Set (Fin p → ℕ)) \ radicalClosure C (X : Set (Fin p → ℕ)) := by
  classical
  let d : ℕ := X.sup fun x ↦ ∑ i, x i
  let S' : AddSubmonoid (Fin p → ℕ) :=
    { carrier := insert 0 {c ∈ C | d < ∑ i, c i}
      zero_mem' := Set.mem_insert 0 _
      add_mem' := fun {u v} hu hv ↦ by
        rcases Set.mem_insert_iff.mp hu with rfl | ⟨huC, hud⟩
        · simpa using hv
        · rcases Set.mem_insert_iff.mp hv with rfl | ⟨hvC, hvd⟩
          · exact Set.mem_insert_of_mem 0 ⟨huC, hud⟩
          · refine Set.mem_insert_of_mem 0 ⟨add_mem huC hvC, ?_⟩
            have hsum : ∑ i, (u + v) i = (∑ i, u i) + (∑ i, v i) := by
              simp [Finset.sum_add_distrib]
            omega }
  have hS'_le : S' ≤ C := by
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | ⟨hyC, _⟩
    · exact zero_mem C
    · exact hyC
  have hS'_fin : ((C : Set (Fin p → ℕ)) \ (S' : Set (Fin p → ℕ))).Finite := by
    let box : Finset (Fin p → ℕ) := Fintype.piFinset fun _ : Fin p ↦ Finset.range (d + 1)
    refine box.finite_toSet.subset fun c ⟨hcC, hcS'⟩ ↦ ?_
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    have hcd : ∑ i, c i ≤ d := by
      by_contra! hgt
      exact hcS' (Set.mem_insert_of_mem 0 ⟨hcC, hgt⟩)
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hcd
  have hS' : IsCSemigroup C S' := ⟨hS.cone, hS'_le, hS'_fin⟩
  refine Set.Subset.antisymm ?_ ?_
  · intro s hsS
    refine ⟨hS.le hsS, fun hrad ↦ ?_⟩
    obtain ⟨_, n, _, hns⟩ := mem_radicalClosure_iff.mp hrad
    exact (mem_gapSet_iff.mp (hDet.1 hns)).2 (S.nsmul_mem hsS n)
  · intro a ⟨haC, ha_not_rad⟩
    let T_a : AddSubmonoid (Fin p → ℕ) := AddSubmonoid.closure (insert a (S' : Set (Fin p → ℕ)))
    have hTa_ge : S' ≤ T_a := fun y hy ↦ AddSubmonoid.subset_closure (Set.mem_insert_of_mem a hy)
    have hTa_le : T_a ≤ C := AddSubmonoid.closure_le.mpr (Set.insert_subset_iff.mpr ⟨haC, hS'_le⟩)
    have hTa : IsCSemigroup C T_a := IsCSemigroup.of_between hS' hTa_ge hTa_le
    have hXTa : (X : Set (Fin p → ℕ)) ⊆ gapSet C T_a := by
      intro x hxX
      have hx_gap : x ∈ gapSet C S := hDet.1 hxX
      have hxC : x ∈ C := (mem_gapSet_iff.mp hx_gap).1
      have hx0 : x ≠ 0 := ne_zero_of_mem_gapSet hx_gap
      refine mem_gapSet_iff.mpr ⟨hxC, fun hxTa ↦ ?_⟩
      obtain ⟨n, s', hs', hns'⟩ := (mem_closure_insert_iff S' a x).mp hxTa
      have hxd : ∑ i, x i ≤ d := Finset.le_sup (f := fun z ↦ ∑ i, z i) (Finset.mem_coe.mp hxX)
      have hs0 : s' = 0 := by
        rcases Set.mem_insert_iff.mp hs' with rfl | ⟨_, hsd⟩
        · rfl
        · have hsum : ∑ i, x i = ∑ i, (n • a) i + ∑ i, s' i := by
            rw [← hns']
            simp [Finset.sum_add_distrib]
          omega
      rw [hs0, add_zero] at hns'
      have hn0 : 0 < n := by
        by_contra! hn
        have hn_zero : n = 0 := Nat.le_zero.mp hn
        rw [hn_zero, zero_smul] at hns'
        exact hx0 hns'.symm
      exact ha_not_rad ⟨haC, n, hn0, hns'.symm ▸ hxX⟩
    have hTaS : T_a ≤ S := hDet.2 T_a hTa hXTa
    exact hTaS (AddSubmonoid.subset_closure (Set.mem_insert a _))

@[expose] public section

/-- A finite subset $X \subseteq \mathcal{C}$ determines the gap set of a $\mathcal{C}$-semigroup
iff $\mathcal{C} \setminus D(X)$ is a $\mathcal{C}$-semigroup. -/
theorem exists_determinesGaps_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    {X : Finset (Fin p → ℕ)} (hX : (X : Set (Fin p → ℕ)) ⊆ (C : Set (Fin p → ℕ))) :
    (∃ S : AddSubmonoid (Fin p → ℕ),
      IsCSemigroup C S ∧ DeterminesGaps C S (X : Set (Fin p → ℕ))) ↔
      ∃ S : AddSubmonoid (Fin p → ℕ),
        (S : Set (Fin p → ℕ)) = (C : Set (Fin p → ℕ)) \ radicalClosure C (X : Set (Fin p → ℕ)) ∧
          IsCSemigroup C S := by
  constructor
  · rintro ⟨S, hS, hDet⟩
    exact ⟨S, eq_sdiff_radicalClosure_of_determinesGaps hS hDet, hS⟩
  · rintro ⟨S, hSeq, hS⟩
    exact ⟨S, hS, determinesGaps_of_eq_sdiff_radicalClosure hX hSeq⟩

/-- A subset $X \subseteq \mathcal{H}(S)$ determines $\mathcal{H}(S)$ iff
$\mathrm{FG}(S) \subseteq X$. -/
theorem determinesGaps_iff_fundamentalGapSet_subset {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S)
    {X : Set (Fin p → ℕ)} (hX : X ⊆ gapSet C S) :
    DeterminesGaps C S X ↔ fundamentalGapSet C S ⊆ X := by
  classical
  have hXfin : X.Finite := hS.finite_gaps.subset hX
  let Xf : Finset (Fin p → ℕ) := hXfin.toFinset
  have hXf_coe : (Xf : Set (Fin p → ℕ)) = X := hXfin.coe_toFinset
  have hDet_f : DeterminesGaps C S (Xf : Set (Fin p → ℕ)) ↔ DeterminesGaps C S X := by
    rw [hXf_coe]
  constructor
  · intro hDet x hxFG
    have hSeq : (S : Set (Fin p → ℕ)) = (C : Set (Fin p → ℕ)) \ radicalClosure C X := by
      have h1 := eq_sdiff_radicalClosure_of_determinesGaps hS (hDet_f.mpr hDet)
      rwa [hXf_coe] at h1
    obtain ⟨hx_gap, h2x, h3x⟩ := mem_fundamentalGapSet_iff.mp hxFG
    obtain ⟨hxC, hxS⟩ := mem_gapSet_iff.mp hx_gap
    have hx_rad : x ∈ radicalClosure C X := by
      by_contra hnot
      exact hxS (SetLike.mem_coe.mp (hSeq.symm ▸ ⟨hxC, hnot⟩))
    obtain ⟨_, n, hn, hnx⟩ := mem_radicalClosure_iff.mp hx_rad
    by_cases hn1 : n = 1
    · simpa [hn1] using hnx
    · have hge2 : 2 ≤ n := by omega
      obtain ⟨a, b, hab⟩ := exists_two_add_three_eq hge2
      have hnxS : n • x ∈ S := by
        rw [← hab, add_nsmul, mul_nsmul, mul_nsmul]
        exact add_mem (S.nsmul_mem h2x a) (S.nsmul_mem h3x b)
      exact ((mem_gapSet_iff.mp (hX hnx)).2 hnxS).elim
  · intro hFG_X
    have hrad_eq : radicalClosure C X = gapSet C S := by
      refine Set.Subset.antisymm ?_ ?_
      · intro a ha
        obtain ⟨haC, n, _, hna⟩ := mem_radicalClosure_iff.mp ha
        refine mem_gapSet_iff.mpr ⟨haC, fun haS ↦ ?_⟩
        exact (mem_gapSet_iff.mp (hX hna)).2 (S.nsmul_mem haS n)
      · intro x hx_gap
        have hx0 : x ≠ 0 := ne_zero_of_mem_gapSet hx_gap
        have hxC : x ∈ C := (mem_gapSet_iff.mp hx_gap).1
        have hinj : Function.Injective (fun k : ℕ ↦ (k + 1) • x) := by
          intro k₁ k₂ hk
          obtain ⟨i, hi⟩ : ∃ i : Fin p, x i ≠ 0 := by
            by_contra! hall
            exact hx0 (funext hall)
          have hci : (k₁ + 1) * x i = (k₂ + 1) * x i := by
            simpa using congr_fun hk i
          have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) hci
          omega
        have hfin : {k : ℕ | (k + 1) • x ∈ gapSet C S}.Finite :=
          hS.finite_gaps.preimage hinj.injOn
        have hne : hfin.toFinset.Nonempty := ⟨0, hfin.mem_toFinset.mpr (by simpa using hx_gap)⟩
        let k₀ : ℕ := hfin.toFinset.max' hne
        have hk₀_gap : (k₀ + 1) • x ∈ gapSet C S := hfin.mem_toFinset.mp (Finset.max'_mem _ hne)
        have hgt_S : ∀ k : ℕ, k₀ < k → (k + 1) • x ∈ S := by
          intro k hk
          have hkC : (k + 1) • x ∈ C := C.nsmul_mem hxC (k + 1)
          by_contra hkS
          have hle := Finset.le_max' hfin.toFinset k (hfin.mem_toFinset.mpr ⟨hkC, hkS⟩)
          exact not_lt_of_ge hle hk
        have h2 : 2 • ((k₀ + 1) • x) ∈ S := by
          rw [← mul_nsmul', show 2 * (k₀ + 1) = (2 * k₀ + 1) + 1 by omega]
          exact hgt_S (2 * k₀ + 1) (by omega)
        have h3 : 3 • ((k₀ + 1) • x) ∈ S := by
          rw [← mul_nsmul', show 3 * (k₀ + 1) = (3 * k₀ + 2) + 1 by omega]
          exact hgt_S (3 * k₀ + 2) (by omega)
        have hfg : (k₀ + 1) • x ∈ fundamentalGapSet C S := ⟨hk₀_gap, h2, h3⟩
        exact ⟨hxC, k₀ + 1, Nat.succ_pos k₀, hFG_X hfg⟩
    have hSeq : (S : Set (Fin p → ℕ)) = (C : Set (Fin p → ℕ)) \ radicalClosure C X := by
      rw [hrad_eq]
      ext y
      simp only [Set.mem_sdiff, SetLike.mem_coe, mem_gapSet_iff]
      exact ⟨fun hy ↦ ⟨hS.le hy, fun h ↦ h.2 hy⟩,
        fun ⟨hyC, hnot⟩ ↦ by_contra fun hyS ↦ hnot ⟨hyC, hyS⟩⟩
    exact determinesGaps_of_eq_sdiff_radicalClosure (fun _ hx ↦ (mem_gapSet_iff.mp (hX hx)).1) hSeq

/-- The fundamental gap set `fundamentalGapSet C S` always determines $\mathcal{H}(S)$. -/
theorem determinesGaps_fundamentalGapSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) :
    DeterminesGaps C S (fundamentalGapSet C S) :=
  (determinesGaps_iff_fundamentalGapSet_subset hS
    (fun _ hx ↦ (mem_fundamentalGapSet_iff.mp hx).1)).mpr Set.Subset.rfl

/-! ### Special gaps as $\le_S$-maximal fundamental gaps and $\mathcal{C}$-irreducibility -/

/-- The special gaps of `S` coincide with the $\le_S$-maximal elements of $\mathrm{FG}(S)$. -/
theorem specialGapSet_eq_maximalsRelLe_fundamentalGapSet {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S) :
    specialGapSet C S = maximalsRelLe (S : Set (Fin p → ℕ)) (fundamentalGapSet C S) := by
  ext x
  rw [mem_specialGapSet_iff, mem_pseudoFrobeniusSet_iff, mem_maximalsRelLe_iff,
    mem_fundamentalGapSet_iff]
  constructor
  · rintro ⟨⟨hx_gap, hPF⟩, h2x⟩
    have hx0 : x ≠ 0 := ne_zero_of_mem_gapSet hx_gap
    have h2x0 : 2 • x ≠ 0 := by
      intro h0
      rw [two_nsmul, add_eq_zero] at h0
      exact hx0 h0.1
    have h3x : 3 • x ∈ S := by
      rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul]
      exact hPF (2 • x) h2x h2x0
    refine ⟨⟨hx_gap, h2x, h3x⟩, fun y hyFG hrel ↦ ?_⟩
    obtain ⟨s, hsS, rfl⟩ := relLe_iff.mp hrel
    by_cases hs0 : s = 0
    · simp [hs0]
    · exfalso
      exact (mem_gapSet_iff.mp (mem_fundamentalGapSet_iff.mp hyFG).1).2 (hPF s hsS hs0)
  · rintro ⟨⟨hx_gap, h2x, h3x⟩, hmax⟩
    refine ⟨⟨hx_gap, fun s hsS hs0 ↦ ?_⟩, h2x⟩
    by_contra hxsS
    have hxs_gap : x + s ∈ gapSet C S :=
      mem_gapSet_iff.mpr ⟨add_mem (mem_gapSet_iff.mp hx_gap).1 (hS.le hsS), hxsS⟩
    have hxs_FG : x + s ∈ fundamentalGapSet C S := by
      refine mem_fundamentalGapSet_iff.mpr ⟨hxs_gap, ?_, ?_⟩
      · rw [nsmul_add]
        exact add_mem h2x (S.nsmul_mem hsS 2)
      · rw [nsmul_add]
        exact add_mem h3x (S.nsmul_mem hsS 3)
    have hrel : relLe (S : Set (Fin p → ℕ)) x (x + s) := relLe_iff.mpr ⟨s, hsS, rfl⟩
    have heq := hmax (x + s) hxs_FG hrel
    exact hs0 (add_left_cancel (heq.trans (add_zero x).symm))

/-- Finite-set version of `specialGapSet_eq_maximalsRelLe_fundamentalGapSet`. -/
theorem specialGaps_eq_filter_fundamentalGaps {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S)
    [DecidablePred
      (fun x ↦ ∀ y ∈ fundamentalGaps C S hS, relLe (S : Set (Fin p → ℕ)) x y → y = x)] :
    specialGaps C S hS =
      (fundamentalGaps C S hS).filter
        (fun x ↦ ∀ y ∈ fundamentalGaps C S hS, relLe (S : Set (Fin p → ℕ)) x y → y = x) := by
  ext x
  rw [mem_specialGaps_iff, specialGapSet_eq_maximalsRelLe_fundamentalGapSet hS,
    mem_maximalsRelLe_iff, Finset.mem_filter, mem_fundamentalGaps_iff]
  simp only [mem_fundamentalGaps_iff]

end

private lemma frobeniusVector_mem_specialGapSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S hS).Nonempty) :
    frobeniusVector C S hS m hne ∈ specialGapSet C S := by
  let f := frobeniusVector C S hS m hne
  have hf_gap : f ∈ gapSet C S := frobeniusVector_mem_gapSet C S hS m hne
  have hfC : f ∈ C := (mem_gapSet_iff.mp hf_gap).1
  have hf0 : f ≠ 0 := ne_zero_of_mem_gapSet hf_gap
  refine mem_specialGapSet_iff.mpr ⟨mem_pseudoFrobeniusSet_iff.mpr ⟨hf_gap, fun s hsS hs0 ↦ ?_⟩, ?_⟩
  · have hlt : ordSyn m f < ordSyn m (f + s) := by
      rw [map_add]
      exact lt_add_of_pos_right _ ((zero_lt_ordSyn_iff m s).mpr hs0)
    by_contra hnotS
    exact not_lt_of_ge (le_frobeniusVector C S hS m hne ⟨add_mem hfC (hS.le hsS), hnotS⟩) hlt
  · have hlt : ordSyn m f < ordSyn m (2 • f) := by
      rw [two_nsmul, map_add]
      exact lt_add_of_pos_right _ ((zero_lt_ordSyn_iff m f).mpr hf0)
    by_contra hnotS
    exact not_lt_of_ge (le_frobeniusVector C S hS m hne ⟨C.nsmul_mem hfC 2, hnotS⟩) hlt

private lemma nsmul_add_mem_of_mem_pseudoFrobeniusSet {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} {x s : Fin p → ℕ}
    (hx : x ∈ pseudoFrobeniusSet C S) (hsS : s ∈ S) (hs0 : s ≠ 0) :
    ∀ j : ℕ, 1 ≤ j → j • x + s ∈ S ∧ j • x + s ≠ 0
  | 0, hj => (Nat.not_succ_le_zero 0 hj).elim
  | 1, _ => by
    rw [one_nsmul]
    exact ⟨hx.2 s hsS hs0, fun h0 ↦ hs0 (add_eq_zero.mp h0).2⟩
  | j + 2, _ => by
    obtain ⟨hmem, hne⟩ := nsmul_add_mem_of_mem_pseudoFrobeniusSet hx hsS hs0 (j + 1) (by omega)
    rw [show j + 2 = 1 + (j + 1) by omega, add_nsmul, one_nsmul, add_assoc]
    exact ⟨hx.2 _ hmem hne, fun h0 ↦ hne (add_eq_zero.mp h0).2⟩

private lemma nsmul_mem_pseudoFrobeniusSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {x : Fin p → ℕ} (hx : x ∈ pseudoFrobeniusSet C S) {j : ℕ} (hj : 1 ≤ j)
    (hgap : j • x ∈ gapSet C S) :
    j • x ∈ pseudoFrobeniusSet C S :=
  mem_pseudoFrobeniusSet_iff.mpr
    ⟨hgap, fun _ hsS hs0 ↦ (nsmul_add_mem_of_mem_pseudoFrobeniusSet hx hsS hs0 j hj).1⟩

private lemma two_smul_eq_imp_eq {p : ℕ} {x y : Fin p → ℕ} (h : 2 • x = 2 • y) : x = y := by
  ext i
  have hi : 2 * x i = 2 * y i := by simpa using congr_fun h i
  omega

@[expose] public section

/-- Characterization of $\mathcal{C}$-irreducibility by `#(specialGaps C S hS) = 1`. -/
theorem isIrreduciblePF_iff_card_specialGaps_eq_one {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S) (m : MonomialOrder (Fin p)) :
    (∃ f : Fin p → ℕ, IsFrobeniusVector C S m f ∧
      (pseudoFrobeniusSet C S = {f} ∨
        ∃ half : Fin p → ℕ, 2 • half = f ∧ pseudoFrobeniusSet C S = {f, half})) ↔
      (specialGaps C S hS).card = 1 := by
  classical
  constructor
  · rintro ⟨f, hf, hPF⟩
    have hne : (gaps C S hS).Nonempty := hf.nonempty_gaps
    have hf_eq : f = frobeniusVector C S hS m hne := hf.eq_frobeniusVector hne
    have hf_SG : f ∈ specialGapSet C S := hf_eq ▸ frobeniusVector_mem_specialGapSet hS m hne
    have hSG_eq : specialGaps C S hS = {f} := by
      ext x
      rw [mem_specialGaps_iff, Finset.mem_singleton]
      constructor
      · intro hxSG
        rcases hPF with hsym | ⟨half, h2half, hpsym⟩
        · have hxPF : x ∈ pseudoFrobeniusSet C S := hxSG.1
          rw [hsym, Set.mem_singleton_iff] at hxPF
          exact hxPF
        · have hxPF : x ∈ pseudoFrobeniusSet C S := hxSG.1
          rw [hpsym, Set.mem_insert_iff, Set.mem_singleton_iff] at hxPF
          rcases hxPF with rfl | rfl
          · rfl
          · exfalso
            have h2xS : 2 • x ∈ S := hxSG.2
            rw [h2half] at h2xS
            exact (mem_gapSet_iff.mp hf.1).2 h2xS
      · rintro rfl
        exact hf_SG
    rw [hSG_eq, Finset.card_singleton]
  · intro hcard
    obtain ⟨g, hg_eq⟩ := Finset.card_eq_one.mp hcard
    have hg_SG : g ∈ specialGapSet C S :=
      mem_specialGaps_iff.mp (hg_eq ▸ Finset.mem_singleton_self g)
    have hne : (gaps C S hS).Nonempty := ⟨g, mem_gaps_iff.mpr hg_SG.1.1⟩
    let f := frobeniusVector C S hS m hne
    have hf_FV : IsFrobeniusVector C S m f := isFrobeniusVector_frobeniusVector C S hS m hne
    have hf_SG : f ∈ specialGaps C S hS :=
      mem_specialGaps_iff.mpr (frobeniusVector_mem_specialGapSet hS m hne)
    rw [hg_eq, Finset.mem_singleton] at hf_SG
    have hSG_eq : ∀ y : Fin p → ℕ, y ∈ specialGapSet C S → y = f := by
      intro y hy
      have hy' : y ∈ specialGaps C S hS := mem_specialGaps_iff.mpr hy
      rw [hg_eq, Finset.mem_singleton, ← hf_SG] at hy'
      exact hy'
    have hf_PF : f ∈ pseudoFrobeniusSet C S := (hf_SG ▸ hg_SG).1
    have htwo_eq_f : ∀ x ∈ pseudoFrobeniusSet C S, x ≠ f → 2 • x = f := by
      intro x hxPF hxf
      have hx_gap : x ∈ gapSet C S := hxPF.1
      have hx0 : x ≠ 0 := ne_zero_of_mem_gapSet hx_gap
      have hxC : x ∈ C := (mem_gapSet_iff.mp hx_gap).1
      have hinj : Function.Injective (fun j : ℕ ↦ (j + 1) • x) := by
        intro j₁ j₂ hj
        obtain ⟨i, hi⟩ : ∃ i : Fin p, x i ≠ 0 := by
          by_contra! hall
          exact hx0 (funext hall)
        have hci : (j₁ + 1) * x i = (j₂ + 1) * x i := by
          simpa using congr_fun hj i
        have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) hci
        omega
      have hfin : {j : ℕ | (j + 1) • x ∈ gapSet C S}.Finite := hS.finite_gaps.preimage hinj.injOn
      have hne_j : hfin.toFinset.Nonempty := ⟨0, hfin.mem_toFinset.mpr (by simpa using hx_gap)⟩
      let j₀ : ℕ := hfin.toFinset.max' hne_j
      let k : ℕ := j₀ + 1
      have hk_gap : k • x ∈ gapSet C S := hfin.mem_toFinset.mp (Finset.max'_mem _ hne_j)
      have hgt_S : ∀ r : ℕ, k < r → r • x ∈ S := by
        intro r hr
        have hrC : r • x ∈ C := C.nsmul_mem hxC r
        by_contra hrS
        have hle := Finset.le_max' hfin.toFinset (r - 1)
          (hfin.mem_toFinset.mpr (by
            rw [Set.mem_ofPred_eq, show r - 1 + 1 = r by omega]
            exact ⟨hrC, hrS⟩))
        omega
      have hk_PF : k • x ∈ pseudoFrobeniusSet C S :=
        nsmul_mem_pseudoFrobeniusSet hxPF (Nat.succ_pos j₀) hk_gap
      have hk2_S : 2 • (k • x) ∈ S := by
        rw [← mul_nsmul']
        exact hgt_S (2 * k) (by omega)
      have hk_eq_f : k • x = f := hSG_eq (k • x) ⟨hk_PF, hk2_S⟩
      have hk_ge2 : 2 ≤ k := by
        by_contra! hk_lt
        have hk1 : k = 1 := by omega
        rw [hk1, one_nsmul] at hk_eq_f
        exact hxf hk_eq_f
      by_cases hk2 : k = 2
      · rwa [hk2] at hk_eq_f
      · exfalso
        have hk3 : 3 ≤ k := by omega
        have hk1_gap : (k - 1) • x ∈ gapSet C S := by
          refine mem_gapSet_iff.mpr ⟨C.nsmul_mem hxC (k - 1), fun hS1 ↦ ?_⟩
          have hk1_0 : (k - 1) • x ≠ 0 := by
            intro h0
            have hlt : 1 ≤ k - 1 := by omega
            obtain ⟨i, hi⟩ : ∃ i : Fin p, x i ≠ 0 := by
              by_contra! hall
              exact hx0 (funext hall)
            have hci : (k - 1) * x i = 0 := by simpa using congr_fun h0 i
            rcases Nat.mul_eq_zero.mp hci with hk0 | hxi0
            · omega
            · exact hi hxi0
          have hfxS : x + (k - 1) • x ∈ S := hxPF.2 _ hS1 hk1_0
          have hsum_eq : x + (k - 1) • x = k • x := by
            conv_lhs => arg 1; rw [← one_nsmul x]
            rw [← add_nsmul]
            congr 1
            omega
          rw [hsum_eq, hk_eq_f] at hfxS
          exact (mem_gapSet_iff.mp hf_FV.1).2 hfxS
        have hk1_PF : (k - 1) • x ∈ pseudoFrobeniusSet C S :=
          nsmul_mem_pseudoFrobeniusSet hxPF (by omega) hk1_gap
        have hk1_2S : 2 • ((k - 1) • x) ∈ S := by
          rw [← mul_nsmul']
          exact hgt_S (2 * (k - 1)) (by omega)
        have hk1_eq_f : (k - 1) • x = f := hSG_eq ((k - 1) • x) ⟨hk1_PF, hk1_2S⟩
        have hdiff : (k - 1) • x + x = (k - 1) • x + 0 := by
          rw [add_zero]
          conv_lhs => arg 2; rw [← one_nsmul x]
          rw [← add_nsmul, show k - 1 + 1 = k by omega, hk_eq_f, hk1_eq_f]
        exact hx0 (add_left_cancel hdiff)
    refine ⟨f, hf_FV, ?_⟩
    by_cases hex : ∃ half ∈ pseudoFrobeniusSet C S, half ≠ f
    · right
      obtain ⟨half, hhalf_PF, hhalf_ne⟩ := hex
      refine ⟨half, htwo_eq_f half hhalf_PF hhalf_ne, ?_⟩
      ext y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hyPF
        by_cases hyf : y = f
        · exact Or.inl hyf
        · exact Or.inr (two_smul_eq_imp_eq
            ((htwo_eq_f y hyPF hyf).trans (htwo_eq_f half hhalf_PF hhalf_ne).symm))
      · rintro (rfl | rfl)
        · exact hf_PF
        · exact hhalf_PF
    · left
      push Not at hex
      ext y
      simp only [Set.mem_singleton_iff]
      exact ⟨fun hy ↦ hex y hy, fun hy ↦ hy ▸ hf_PF⟩

/-- Characterization of $\mathcal{C}$-irreducibility by the cardinality of the maximal fundamental
gaps filter on `fundamentalGaps C S hS`. -/
theorem isIrreduciblePF_iff_card_filter_fundamentalGaps_eq_one {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S) (m : MonomialOrder (Fin p))
    [DecidablePred
      (fun x ↦ ∀ y ∈ fundamentalGaps C S hS, relLe (S : Set (Fin p → ℕ)) x y → y = x)] :
    (∃ f : Fin p → ℕ, IsFrobeniusVector C S m f ∧
      (pseudoFrobeniusSet C S = {f} ∨
        ∃ half : Fin p → ℕ, 2 • half = f ∧ pseudoFrobeniusSet C S = {f, half})) ↔
      ((fundamentalGaps C S hS).filter
        (fun x ↦ ∀ y ∈ fundamentalGaps C S hS, relLe (S : Set (Fin p → ℕ)) x y → y = x)).card =
        1 := by
  rw [← specialGaps_eq_filter_fundamentalGaps hS]
  exact isIrreduciblePF_iff_card_specialGaps_eq_one hS m

/-- Characterization of $\mathcal{C}$-irreducibility by
`(maximalsRelLe (S : Set (Fin p → ℕ)) (fundamentalGapSet C S)).encard = 1`. -/
theorem isIrreduciblePF_iff_encard_maximalsRelLe_fundamentalGapSet_eq_one {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S) (m : MonomialOrder (Fin p)) :
    (∃ f : Fin p → ℕ, IsFrobeniusVector C S m f ∧
      (pseudoFrobeniusSet C S = {f} ∨
        ∃ half : Fin p → ℕ, 2 • half = f ∧ pseudoFrobeniusSet C S = {f, half})) ↔
      (maximalsRelLe (S : Set (Fin p → ℕ)) (fundamentalGapSet C S)).encard = 1 := by
  rw [isIrreduciblePF_iff_card_specialGaps_eq_one hS m,
    ← specialGapSet_eq_maximalsRelLe_fundamentalGapSet hS]
  have hcoe : (specialGaps C S hS : Set (Fin p → ℕ)) = specialGapSet C S := by
    ext x
    simp
  rw [← hcoe, Set.encard_coe_eq_coe_finsetCard, Nat.cast_eq_one]

end

end Papers.arxiv_2305_05044
