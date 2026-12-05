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
# Symmetric and Pseudo-Symmetric $\mathcal{C}$-Semigroups

This module formalizes Section 2 ("Symmetric and pseudo-symmetric $\mathcal{C}$-semigroups")
of García-García, Marín-Aragón, Sánchez-Loureiro, and Vigneron-Tenorio (*Some properties of
affine $\mathcal{C}$-semigroups*, `arXiv:2305.05044`): symmetric, pseudo-symmetric, and
$\mathcal{C}$-irreducible $\mathcal{C}$-semigroups, lower ideals $I_S(\mathbf{n})$, Apéry sets
$\mathrm{Ap}(S, \mathbf{b})$, and the generalized Frobenius number $\mathcal{F}(S)$.

## Main declarations

- `IsSymmetric`, `IsPseudoSymmetric`, `IsCIrreducible`: symmetry, pseudo-symmetry, and
  $\mathcal{C}$-irreducibility of a $\mathcal{C}$-semigroup relative to a monomial order.
- `idealBelow`, `idealBelow_finite`, `idealBelowFinset`: the lower ideal
  $I_S(\mathbf{n}) = \{\mathbf{s} \in S \mid \mathbf{s} \le_{\mathcal{C}} \mathbf{n}\}$.
- `mem_idealBelow_frobenius_iff_sub_mem_gapSet`, `card_idealBelow_le_genus`: Remark 2
  ($\mathbf{s} \in I_S(F(S)) \iff F(S) - \mathbf{s} \in \mathcal{H}(S)$ and
  $\#I_S(F(S)) \le g(S)$).
- `isSymmetric_iff_genus_eq_card_idealBelow`,
  `isPseudoSymmetric_iff_genus_eq_one_add_card_idealBelow`: Propositions 3 and 4.
- `aperySet`, `aperySetFinset`, `pseudoFrobeniusSet_eq_apery_maximals`,
  `isSymmetric_iff_maximalsRelLe_aperySet`, `isPseudoSymmetric_iff_maximalsRelLe_aperySet`:
  Apéry sets, Proposition 5, and Corollaries 6 and 7.
- `generalizedFrobeniusNumber`, `isSymmetric_iff_two_mul_genus_eq`,
  `isPseudoSymmetric_iff_two_mul_genus_eq`: $\mathcal{F}(S)$ and Corollaries 8 and 9.

## Source correspondence

- `fundamental_gaps.tex`, Section 2:
  Remark 2, Proposition 3, Proposition 4, Proposition 5, and Corollaries 6–9.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_05044

@[expose] public section

/-! ### Private helper lemmas -/

private lemma half_notMem_of_two_nsmul_eq {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {f half : Fin p → ℕ} (hf : f ∉ S) (hhalf : 2 • half = f) : half ∉ S :=
  fun hmem ↦ hf (hhalf ▸ S.nsmul_mem hmem 2)

private lemma half_ne_of_two_nsmul_eq {p : ℕ} {f half : Fin p → ℕ}
    (hf0 : f ≠ 0) (hhalf : 2 • half = f) : half ≠ f := by
  intro heq
  apply hf0
  rw [← hhalf, heq]
  ext i
  have hi : (2 • half) i = f i := congr_fun hhalf i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
  rw [heq] at hi
  omega

private lemma half_mem_gapSet_of_two_nsmul_eq {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) {f half : Fin p → ℕ}
    (hf : f ∈ gapSet C S) (hhalf : 2 • half = f) : half ∈ gapSet C S := by
  rw [mem_gapSet_iff] at hf ⊢
  exact ⟨(h.cone.nsmul_mem_iff (by decide) half).mp (hhalf ▸ hf.1),
    half_notMem_of_two_nsmul_eq hf.2 hhalf⟩

private lemma add_mem_of_isFrobeniusVector {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} {f x : Fin p → ℕ} (hf : IsFrobeniusVector C S m f)
    (hxC : x ∈ C) (hx0 : x ≠ 0) : f + x ∈ S := by
  have hf' := (isFrobeniusVector_iff C S m f).mp hf
  by_contra hnotS
  have hmemC : f + x ∈ C := C.add_mem (mem_gapSet_iff.mp hf'.1).1 hxC
  have hle : ordSyn m (f + x) ≤ ordSyn m f := hf'.2 (f + x) (mem_gapSet_iff.mpr ⟨hmemC, hnotS⟩)
  have hlt : ordSyn m f < ordSyn m (f + x) := by
    rw [map_add]
    exact lt_add_of_pos_right (ordSyn m f) ((zero_lt_ordSyn_iff m x).mpr hx0)
  exact not_lt_of_ge hle hlt

private lemma eq_frobenius_of_mem_pseudoFrobenius_add_eq {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} {m : MonomialOrder (Fin p)} {f x : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) (hx : x ∈ pseudoFrobeniusSet C S)
    {s : Fin p → ℕ} (hs : s ∈ S) (hsum : x + s = f) : x = f := by
  by_cases hs0 : s = 0
  · simpa [hs0] using hsum
  · exfalso
    have hfS : f ∈ S := hsum ▸ (mem_pseudoFrobeniusSet_iff.mp hx).2 s hs hs0
    exact (mem_gapSet_iff.mp ((isFrobeniusVector_iff C S m f).mp hf).1).2 hfS

/-! ### Symmetry, pseudo-symmetry, and $\mathcal{C}$-irreducibility -/

/-- Every Frobenius vector of a `C`-semigroup belongs to `pseudoFrobeniusSet C S`. -/
theorem IsFrobeniusVector.mem_pseudoFrobeniusSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) : f ∈ pseudoFrobeniusSet C S :=
  mem_pseudoFrobeniusSet_iff.mpr ⟨((isFrobeniusVector_iff C S m f).mp hf).1,
    fun _ hsS hs0 ↦ add_mem_of_isFrobeniusVector hf (h.le hsS) hs0⟩

/-- For any Frobenius vector `f`, `2 • f ∈ S`. -/
theorem IsFrobeniusVector.two_nsmul_mem {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) : 2 • f ∈ S := by
  rw [two_nsmul]
  exact add_mem_of_isFrobeniusVector hf
    (mem_gapSet_iff.mp ((isFrobeniusVector_iff C S m f).mp hf).1).1 hf.ne_zero

/-- A `C`-semigroup `S` is symmetric relative to `m` if it has a Frobenius vector `f` such that
`PF(S) = {f}`. -/
def IsSymmetric {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p)) : Prop :=
  ∃ f : Fin p → ℕ, IsFrobeniusVector C S m f ∧ pseudoFrobeniusSet C S = {f}

/-- Definitional unfolding of `IsSymmetric`. -/
lemma isSymmetric_iff {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p)) :
    IsSymmetric C S m ↔
      ∃ f : Fin p → ℕ, IsFrobeniusVector C S m f ∧ pseudoFrobeniusSet C S = {f} :=
  Iff.rfl

/-- Any symmetric `C`-semigroup has a nonempty gap set. -/
lemma IsSymmetric.nonempty_gaps {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} (h : IsCSemigroup C S) (hsym : IsSymmetric C S m) :
    (gaps C S h).Nonempty := by
  obtain ⟨_, hf, -⟩ := (isSymmetric_iff C S m).mp hsym
  exact hf.nonempty_gaps

/-- For a symmetric `C`-semigroup, `pseudoFrobeniusSet C S = {frobeniusVector C S h m hne}`. -/
lemma IsSymmetric.pseudoFrobeniusSet_eq {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} (h : IsCSemigroup C S) (hne : (gaps C S h).Nonempty)
    (hsym : IsSymmetric C S m) :
    pseudoFrobeniusSet C S = {frobeniusVector C S h m hne} := by
  obtain ⟨f, hf, hpf⟩ := (isSymmetric_iff C S m).mp hsym
  rw [hpf, hf.eq_frobeniusVector hne]

/-- Equivalence characterizing `IsSymmetric` when `gaps C S h` is nonempty. -/
lemma isSymmetric_iff_pseudoFrobeniusSet_eq {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty) :
    IsSymmetric C S m ↔ pseudoFrobeniusSet C S = {frobeniusVector C S h m hne} :=
  ⟨fun hsym ↦ hsym.pseudoFrobeniusSet_eq h hne,
    fun hpf ↦ (isSymmetric_iff C S m).mpr
      ⟨frobeniusVector C S h m hne, isFrobeniusVector_frobeniusVector C S h m hne, hpf⟩⟩

/-- For a symmetric `C`-semigroup, `pseudoFrobenius C S h = {frobeniusVector C S h m hne}`. -/
lemma IsSymmetric.pseudoFrobenius_eq {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} (h : IsCSemigroup C S) (hne : (gaps C S h).Nonempty)
    (hsym : IsSymmetric C S m) :
    pseudoFrobenius C S h = {frobeniusVector C S h m hne} := by
  apply Finset.coe_injective
  rw [coe_pseudoFrobenius, Finset.coe_singleton]
  exact hsym.pseudoFrobeniusSet_eq h hne

/-- A `C`-semigroup `S` is pseudo-symmetric relative to `m` if it has a Frobenius vector `f` and
`half : Fin p → ℕ` with `2 • half = f` such that `PF(S) = {f, half}`. -/
def IsPseudoSymmetric {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p)) :
    Prop :=
  ∃ f half : Fin p → ℕ,
    IsFrobeniusVector C S m f ∧ 2 • half = f ∧ pseudoFrobeniusSet C S = {f, half}

/-- Definitional unfolding of `IsPseudoSymmetric`. -/
lemma isPseudoSymmetric_iff {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (m : MonomialOrder (Fin p)) :
    IsPseudoSymmetric C S m ↔
      ∃ f half : Fin p → ℕ,
        IsFrobeniusVector C S m f ∧ 2 • half = f ∧ pseudoFrobeniusSet C S = {f, half} :=
  Iff.rfl

/-- Any pseudo-symmetric `C`-semigroup has a nonempty gap set. -/
lemma IsPseudoSymmetric.nonempty_gaps {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} (h : IsCSemigroup C S) (hps : IsPseudoSymmetric C S m) :
    (gaps C S h).Nonempty := by
  obtain ⟨_, _, hf, -, -⟩ := (isPseudoSymmetric_iff C S m).mp hps
  exact hf.nonempty_gaps

/-- In a pseudo-symmetric `C`-semigroup, the half-Frobenius element is a gap distinct from `f`. -/
lemma IsPseudoSymmetric.half_mem_gapSet_and_ne {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} (h : IsCSemigroup C S) {f half : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) (hhalf : 2 • half = f) :
    half ∈ gapSet C S ∧ half ≠ f :=
  ⟨half_mem_gapSet_of_two_nsmul_eq h ((isFrobeniusVector_iff C S m f).mp hf).1 hhalf,
    half_ne_of_two_nsmul_eq hf.ne_zero hhalf⟩

/-- For a pseudo-symmetric `C`-semigroup, extracts `half` with `2 • half = frobeniusVector` and
`PF(S) = {frobeniusVector, half}`. -/
lemma IsPseudoSymmetric.exists_half {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} (h : IsCSemigroup C S) (hne : (gaps C S h).Nonempty)
    (hps : IsPseudoSymmetric C S m) :
    ∃ half : Fin p → ℕ,
      2 • half = frobeniusVector C S h m hne ∧
        pseudoFrobeniusSet C S = {frobeniusVector C S h m hne, half} := by
  obtain ⟨f, half, hf, hhalf, hpf⟩ := (isPseudoSymmetric_iff C S m).mp hps
  obtain rfl : f = frobeniusVector C S h m hne := hf.eq_frobeniusVector hne
  exact ⟨half, hhalf, hpf⟩

/-- Equivalence characterizing `IsPseudoSymmetric` when `gaps C S h` is nonempty. -/
lemma isPseudoSymmetric_iff_pseudoFrobeniusSet_eq {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty) :
    IsPseudoSymmetric C S m ↔
      ∃ half : Fin p → ℕ,
        2 • half = frobeniusVector C S h m hne ∧
          pseudoFrobeniusSet C S = {frobeniusVector C S h m hne, half} :=
  ⟨fun hps ↦ hps.exists_half h hne,
    fun ⟨half, hhalf, hpf⟩ ↦ (isPseudoSymmetric_iff C S m).mpr
      ⟨frobeniusVector C S h m hne, half,
        isFrobeniusVector_frobeniusVector C S h m hne, hhalf, hpf⟩⟩

/-- No semigroup is simultaneously symmetric and pseudo-symmetric. -/
theorem IsSymmetric.not_isPseudoSymmetric {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} (hsym : IsSymmetric C S m) : ¬ IsPseudoSymmetric C S m := by
  intro hps
  obtain ⟨f₁, hf₁, hpf₁⟩ := (isSymmetric_iff C S m).mp hsym
  obtain ⟨f₂, half, hf₂, hhalf, hpf₂⟩ := (isPseudoSymmetric_iff C S m).mp hps
  obtain rfl : f₁ = f₂ := hf₁.unique hf₂
  have hmem : half ∈ ({f₁} : Set (Fin p → ℕ)) := by
    rw [← hpf₁, hpf₂]
    exact Set.mem_insert_of_mem f₁ (Set.mem_singleton half)
  exact half_ne_of_two_nsmul_eq hf₂.ne_zero hhalf (Set.mem_singleton_iff.mp hmem)

/-- A `C`-semigroup `S` is `C`-irreducible relative to `m` if it is either symmetric or
pseudo-symmetric. -/
def IsCIrreducible {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p)) :
    Prop :=
  IsSymmetric C S m ∨ IsPseudoSymmetric C S m

/-- Definitional unfolding of `IsCIrreducible`. -/
lemma isCIrreducible_iff {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p)) :
    IsCIrreducible C S m ↔ IsSymmetric C S m ∨ IsPseudoSymmetric C S m :=
  Iff.rfl

/-- Any `C`-irreducible `C`-semigroup has a nonempty gap set. -/
lemma IsCIrreducible.nonempty_gaps {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} (h : IsCSemigroup C S) (hirr : IsCIrreducible C S m) :
    (gaps C S h).Nonempty :=
  ((isCIrreducible_iff C S m).mp hirr).elim (fun hsym ↦ hsym.nonempty_gaps h)
    fun hps ↦ hps.nonempty_gaps h

/-- For a `C`-irreducible `C`-semigroup, `specialGapSet C S` is `{frobeniusVector C S h m hne}`. -/
theorem IsCIrreducible.specialGapSet_eq {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) {m : MonomialOrder (Fin p)} (hne : (gaps C S h).Nonempty)
    (hirr : IsCIrreducible C S m) :
    specialGapSet C S = {frobeniusVector C S h m hne} := by
  let f := frobeniusVector C S h m hne
  have hf := isFrobeniusVector_frobeniusVector C S h m hne
  rcases (isCIrreducible_iff C S m).mp hirr with hsym | hps
  · ext x
    simp only [mem_specialGapSet_iff, hsym.pseudoFrobeniusSet_eq h hne, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hx ▸ hf.two_nsmul_mem⟩⟩
  · obtain ⟨half, hhalf, hpf⟩ := hps.exists_half h hne
    ext x
    simp only [mem_specialGapSet_iff, hpf, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hx ↦ ⟨Or.inl hx, hx ▸ hf.two_nsmul_mem⟩⟩
    rintro ⟨rfl | rfl, hx2⟩
    · rfl
    · exact ((mem_gapSet_iff.mp ((isFrobeniusVector_iff C S m _).mp hf).1).2
        (hhalf ▸ hx2)).elim

/-! ### Ideal below $\mathbf{n}$ and Remark 2 -/

/-- The lower ideal $I_S(\mathbf{n}) = \{\mathbf{s} \in S \mid \mathbf{s} \le_{\mathcal{C}}
\mathbf{n}\}$. -/
def idealBelow {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (n : Fin p → ℕ) : Set (Fin p → ℕ) :=
  {s ∈ S | relLe (C : Set (Fin p → ℕ)) s n}

/-- Membership in `idealBelow C S n`. -/
lemma mem_idealBelow_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {n s : Fin p → ℕ} :
    s ∈ idealBelow C S n ↔ s ∈ S ∧ relLe (C : Set (Fin p → ℕ)) s n :=
  Iff.rfl

/-- For every `n : Fin p → ℕ`, `idealBelow C S n` is finite. -/
theorem idealBelow_finite {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (n : Fin p → ℕ) :
    (idealBelow C S n).Finite := by
  classical
  let box : Finset (Fin p → ℕ) := Fintype.piFinset fun i : Fin p ↦ Finset.range (n i + 1)
  refine box.finite_toSet.subset fun s hs ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact le_of_relLe ((mem_idealBelow_iff.mp hs).2) i

/-- The finite set `idealBelowFinset C S n` representing $I_S(\mathbf{n})$. -/
noncomputable def idealBelowFinset {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (n : Fin p → ℕ) :
    Finset (Fin p → ℕ) :=
  (idealBelow_finite C S n).toFinset

/-- Membership in `idealBelowFinset C S n`. -/
@[simp]
lemma mem_idealBelowFinset_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {n s : Fin p → ℕ} :
    s ∈ idealBelowFinset C S n ↔ s ∈ idealBelow C S n :=
  (idealBelow_finite C S n).mem_toFinset

/-- Coercion of `idealBelowFinset C S n` to a set equals `idealBelow C S n`. -/
@[simp]
lemma coe_idealBelowFinset {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (n : Fin p → ℕ) :
    (idealBelowFinset C S n : Set (Fin p → ℕ)) = idealBelow C S n :=
  (idealBelow_finite C S n).coe_toFinset

/-- **Remark 2** (`arXiv:2305.05044`, Section 2, additive form): for a Frobenius vector `f` and
`s ∈ S`, `s ∈ I_S(f)` iff there exists a gap `x ∈ H(S)` such that `s + x = f`. -/
theorem mem_idealBelow_frobenius_iff_exists_gap {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} {f s : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) (hs : s ∈ S) :
    s ∈ idealBelow C S f ↔ ∃ x ∈ gapSet C S, s + x = f := by
  rw [mem_idealBelow_iff, relLe_iff]
  constructor
  · rintro ⟨_, x, hxC, hsum⟩
    refine ⟨x, mem_gapSet_iff.mpr ⟨hxC, fun hxS ↦ ?_⟩, hsum⟩
    exact (mem_gapSet_iff.mp ((isFrobeniusVector_iff C S m f).mp hf).1).2
      (hsum ▸ S.add_mem hs hxS)
  · rintro ⟨x, hx, hsum⟩
    exact ⟨hs, x, (mem_gapSet_iff.mp hx).1, hsum⟩

/-- **Remark 2** (`arXiv:2305.05044`, Section 2, subtraction form): for a Frobenius vector `f`
and `s ∈ S`, `s ∈ I_S(f)` iff `s ≤_C f` and `natVecSub f s ∈ H(S)`. -/
theorem mem_idealBelow_frobenius_iff_sub_mem_gapSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} {f s : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) (hs : s ∈ S) :
    s ∈ idealBelow C S f ↔ relLe (C : Set (Fin p → ℕ)) s f ∧ natVecSub f s ∈ gapSet C S := by
  constructor
  · intro hmem
    obtain ⟨x, hx, hsum⟩ := (mem_idealBelow_frobenius_iff_exists_gap hf hs).mp hmem
    exact ⟨(mem_idealBelow_iff.mp hmem).2, natVecSub_eq_of_add_eq hsum ▸ hx⟩
  · rintro ⟨hrel, _⟩
    exact mem_idealBelow_iff.mpr ⟨hs, hrel⟩

/-- Coordinatewise order variant of Remark 2: for a Frobenius vector `f` and `s ∈ S`,
`s ∈ I_S(f)` iff `s ≤ f` and `natVecSub f s ∈ H(S)`. -/
theorem mem_idealBelow_frobenius_iff_le_sub_mem_gapSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} {f s : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) (hs : s ∈ S) :
    s ∈ idealBelow C S f ↔ s ≤ f ∧ natVecSub f s ∈ gapSet C S := by
  constructor
  · intro hmem
    have hsub := (mem_idealBelow_frobenius_iff_sub_mem_gapSet hf hs).mp hmem
    exact ⟨le_of_relLe hsub.1, hsub.2⟩
  · rintro ⟨hle, hgap⟩
    refine (mem_idealBelow_frobenius_iff_exists_gap hf hs).mpr ⟨natVecSub f s, hgap, ?_⟩
    ext i
    simp only [Pi.add_apply, natVecSub_apply]
    exact Nat.add_sub_of_le (hle i)

private lemma card_idealBelowFinset_eq_card_filter_gaps {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (h : IsCSemigroup C S) (m : MonomialOrder (Fin p))
    (hne : (gaps C S h).Nonempty)
    [DecidablePred fun x ↦ ∃ s ∈ S, x + s = frobeniusVector C S h m hne] :
    (idealBelowFinset C S (frobeniusVector C S h m hne)).card =
      ((gaps C S h).filter fun x ↦
        ∃ s ∈ S, x + s = frobeniusVector C S h m hne).card := by
  let f := frobeniusVector C S h m hne
  have hf := isFrobeniusVector_frobeniusVector C S h m hne
  have himg : (idealBelowFinset C S f).image (fun s ↦ natVecSub f s) =
      (gaps C S h).filter fun x ↦ ∃ s ∈ S, x + s = f := by
    ext x
    simp only [Finset.mem_image, mem_idealBelowFinset_iff, Finset.mem_filter, mem_gaps_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hsS : s ∈ S := (mem_idealBelow_iff.mp hs).1
      obtain ⟨y, hy, hsum⟩ := (mem_idealBelow_frobenius_iff_exists_gap hf hsS).mp hs
      exact ⟨natVecSub_eq_of_add_eq hsum ▸ hy, s, hsS,
        natVecSub_eq_of_add_eq hsum ▸ add_comm y s ▸ hsum⟩
    · rintro ⟨hx, s, hsS, hsum⟩
      have hadd : s + x = f := add_comm x s ▸ hsum
      exact ⟨s, (mem_idealBelow_frobenius_iff_exists_gap hf hsS).mpr ⟨x, hx, hadd⟩,
        natVecSub_eq_of_add_eq hadd⟩
  have hinj : Set.InjOn (fun s ↦ natVecSub f s) (idealBelowFinset C S f : Set (Fin p → ℕ)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, mem_idealBelowFinset_iff] at hs₁ hs₂
    obtain ⟨_, _, hsum₁⟩ :=
      (mem_idealBelow_frobenius_iff_exists_gap hf (mem_idealBelow_iff.mp hs₁).1).mp hs₁
    obtain ⟨_, _, hsum₂⟩ :=
      (mem_idealBelow_frobenius_iff_exists_gap hf (mem_idealBelow_iff.mp hs₂).1).mp hs₂
    have h₁ : s₁ + natVecSub f s₁ = f := add_natVecSub_of_add_eq hsum₁
    rw [heq] at h₁
    exact add_right_cancel (h₁.trans (add_natVecSub_of_add_eq hsum₂).symm)
  rw [← himg, Finset.card_image_of_injOn hinj]

/-- **Remark 2** (`arXiv:2305.05044`, Section 2, cardinality bound): `#I_S(F(S)) ≤ g(S)`. -/
theorem card_idealBelow_le_genus {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty) :
    (idealBelowFinset C S (frobeniusVector C S h m hne)).card ≤ genus C S h := by
  classical
  rw [card_idealBelowFinset_eq_card_filter_gaps h m hne, genus_def]
  exact Finset.card_filter_le _ _

/-! ### Characterizations of symmetry and pseudo-symmetry (Propositions 3 and 4) -/

/-- **Proposition 3** (`arXiv:2305.05044`, Section 2): a `C`-semigroup `S` is symmetric iff
`g(S) = #I_S(F(S))`. -/
theorem isSymmetric_iff_genus_eq_card_idealBelow {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty) :
    IsSymmetric C S m ↔
      genus C S h = (idealBelowFinset C S (frobeniusVector C S h m hne)).card := by
  classical
  let f := frobeniusVector C S h m hne
  have hf := isFrobeniusVector_frobeniusVector C S h m hne
  let P : (Fin p → ℕ) → Prop := fun x ↦ ∃ s ∈ S, x + s = f
  have hcard_iff : (gaps C S h).card = ((gaps C S h).filter P).card ↔
      ∀ x ∈ gaps C S h, P x := by
    refine ⟨fun heq x hx ↦ ?_, fun hall ↦ by rw [Finset.filter_eq_self.mpr hall]⟩
    have hsub : (gaps C S h).filter P = gaps C S h :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) heq.le
    exact (Finset.mem_filter.mp (hsub ▸ hx)).2
  rw [card_idealBelowFinset_eq_card_filter_gaps h m hne, genus_def, hcard_iff,
    isSymmetric_iff_pseudoFrobeniusSet_eq h m hne]
  constructor
  · intro hpf x hx
    obtain ⟨g, hgPF, s, hsS, hsum⟩ :=
      exists_pseudoFrobenius_add_eq_of_mem_gapSet h m (mem_gaps_iff.mp hx)
    rw [hpf] at hgPF
    exact ⟨s, hsS, hsum.trans (Set.mem_singleton_iff.mp hgPF)⟩
  · intro hall
    ext x
    rw [Set.mem_singleton_iff]
    refine ⟨fun hxPF ↦ ?_, fun hx ↦ hx ▸ hf.mem_pseudoFrobeniusSet h⟩
    obtain ⟨s, hsS, hsum⟩ := hall x (mem_gaps_iff.mpr (mem_pseudoFrobeniusSet_iff.mp hxPF).1)
    exact eq_frobenius_of_mem_pseudoFrobenius_add_eq hf hxPF hsS hsum

/-- **Proposition 4** (`arXiv:2305.05044`, Section 2): a `C`-semigroup `S` is pseudo-symmetric
iff `g(S) = 1 + #I_S(F(S))` and `F(S) / 2 ∈ ℕ^p` (witnessed by `∃ half, 2 • half = F(S)`). -/
theorem isPseudoSymmetric_iff_genus_eq_one_add_card_idealBelow {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (h : IsCSemigroup C S) (m : MonomialOrder (Fin p))
    (hne : (gaps C S h).Nonempty) :
    IsPseudoSymmetric C S m ↔
      genus C S h = 1 + (idealBelowFinset C S (frobeniusVector C S h m hne)).card ∧
        ∃ half : Fin p → ℕ, 2 • half = frobeniusVector C S h m hne := by
  classical
  let f := frobeniusVector C S h m hne
  have hf := isFrobeniusVector_frobeniusVector C S h m hne
  let P : (Fin p → ℕ) → Prop := fun x ↦ ∃ s ∈ S, x + s = f
  have hsplit : ((gaps C S h).filter P).card +
      ((gaps C S h).filter fun x ↦ ¬ P x).card = (gaps C S h).card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have hsum1 : ∑ x ∈ gaps C S h, ((if P x then 1 else 0) + if ¬ P x then 1 else 0) =
        ∑ _ ∈ gaps C S h, 1 := Finset.sum_congr rfl fun x _ ↦ by by_cases hx : P x <;> simp [hx]
    simpa using hsum1
  have hcard_one_iff : genus C S h = 1 + (idealBelowFinset C S f).card ↔
      ((gaps C S h).filter fun x ↦ ¬ P x).card = 1 := by
    rw [card_idealBelowFinset_eq_card_filter_gaps h m hne, genus_def]
    change _ = 1 + ((gaps C S h).filter P).card ↔ _
    omega
  have hnotP_half : ∀ half : Fin p → ℕ, 2 • half = f → ¬ P half := by
    intro half hhalf ⟨s, hsS, hsum⟩
    have hseq : s = half := add_left_cancel (hsum.trans ((two_nsmul half).symm.trans hhalf).symm)
    exact half_notMem_of_two_nsmul_eq
      (mem_gapSet_iff.mp ((isFrobeniusVector_iff C S m f).mp hf).1).2 hhalf (hseq ▸ hsS)
  rw [hcard_one_iff]
  constructor
  · intro hps
    obtain ⟨half, hhalf, hpf⟩ := hps.exists_half h hne
    have hhalf_PF : half ∈ pseudoFrobeniusSet C S :=
      hpf ▸ Set.mem_insert_of_mem f (Set.mem_singleton half)
    have hfilt : (gaps C S h).filter (fun x ↦ ¬ P x) = {half} := by
      ext y
      simp only [Finset.mem_filter, mem_gaps_iff, Finset.mem_singleton]
      refine ⟨?_, fun hy ↦ hy ▸ ⟨(mem_pseudoFrobeniusSet_iff.mp hhalf_PF).1, hnotP_half half hhalf⟩⟩
      rintro ⟨hy, hnPy⟩
      obtain ⟨g, hgPF, s, hsS, hsum⟩ := exists_pseudoFrobenius_add_eq_of_mem_gapSet h m hy
      rw [hpf] at hgPF
      rcases Set.mem_insert_iff.mp hgPF with hg_eq | hg_eq
      · exact (hnPy ⟨s, hsS, hsum.trans hg_eq⟩).elim
      · have hgs : y + s = half := hsum.trans (Set.mem_singleton_iff.mp hg_eq)
        by_cases hs0 : s = 0
        · simpa [hs0] using hgs
        · have hshalf : s + half ∈ S :=
            add_comm s half ▸ (mem_pseudoFrobeniusSet_iff.mp hhalf_PF).2 s hsS hs0
          exact (hnPy ⟨s + half, hshalf, by rw [← add_assoc, hgs, ← two_nsmul, hhalf]⟩).elim
    exact ⟨by rw [hfilt, Finset.card_singleton], ⟨half, hhalf⟩⟩
  · rintro ⟨hcard1, half, hhalf⟩
    have hhalf_gap : half ∈ gapSet C S :=
      half_mem_gapSet_of_two_nsmul_eq h ((isFrobeniusVector_iff C S m f).mp hf).1 hhalf
    have hhalf_mem : half ∈ (gaps C S h).filter fun x ↦ ¬ P x :=
      Finset.mem_filter.mpr ⟨mem_gaps_iff.mpr hhalf_gap, hnotP_half half hhalf⟩
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcard1
    have hfilt : (gaps C S h).filter (fun x ↦ ¬ P x) = {half} :=
      (Finset.mem_singleton.mp (hx₀ ▸ hhalf_mem)) ▸ hx₀
    refine (isPseudoSymmetric_iff_pseudoFrobeniusSet_eq h m hne).mpr ⟨half, hhalf, ?_⟩
    ext y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hyPF
      by_cases hPy : P y
      · obtain ⟨s, hsS, hsum⟩ := hPy
        exact Or.inl (eq_frobenius_of_mem_pseudoFrobenius_add_eq hf hyPF hsS hsum)
      · right
        have hy_mem : y ∈ (gaps C S h).filter fun x ↦ ¬ P x :=
          Finset.mem_filter.mpr ⟨mem_gaps_iff.mpr (mem_pseudoFrobeniusSet_iff.mp hyPF).1, hPy⟩
        exact Finset.mem_singleton.mp (hfilt ▸ hy_mem)
    · rintro (hy_eq | hy_eq)
      · exact hy_eq ▸ hf.mem_pseudoFrobeniusSet h
      · rw [hy_eq, mem_pseudoFrobeniusSet_iff]
        refine ⟨hhalf_gap, fun s hsS hs0 ↦ ?_⟩
        by_contra hnotS
        have hgap : half + s ∈ gapSet C S :=
          mem_gapSet_iff.mpr ⟨C.add_mem (mem_gapSet_iff.mp hhalf_gap).1 (h.le hsS), hnotS⟩
        have hPs : P (half + s) := by
          by_contra hnPs
          have hmem : half + s ∈ (gaps C S h).filter fun x ↦ ¬ P x :=
            Finset.mem_filter.mpr ⟨mem_gaps_iff.mpr hgap, hnPs⟩
          have hmem' : half + s ∈ ({half} : Finset (Fin p → ℕ)) := hfilt ▸ hmem
          exact hs0 (add_left_cancel (a := half)
            (by simpa using Finset.mem_singleton.mp hmem'))
        obtain ⟨t, htS, hsum⟩ := hPs
        have hst_eq : s + t = half := add_left_cancel (a := half)
          (by rw [← add_assoc, hsum, ← two_nsmul, hhalf])
        exact (mem_gapSet_iff.mp hhalf_gap).2 (hst_eq ▸ S.add_mem hsS htS)

/-- Characterization of `C`-irreducibility via genus and `#I_S(F(S))`. -/
theorem isCIrreducible_iff_genus_eq {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty) :
    IsCIrreducible C S m ↔
      genus C S h = (idealBelowFinset C S (frobeniusVector C S h m hne)).card ∨
        (genus C S h = 1 + (idealBelowFinset C S (frobeniusVector C S h m hne)).card ∧
          ∃ half : Fin p → ℕ, 2 • half = frobeniusVector C S h m hne) := by
  rw [isCIrreducible_iff, isSymmetric_iff_genus_eq_card_idealBelow h m hne,
    isPseudoSymmetric_iff_genus_eq_one_add_card_idealBelow h m hne]

/-! ### Apéry sets, Proposition 5, and Corollaries 6 and 7 -/

/-- The Apéry set $\mathrm{Ap}(S, \mathbf{b}) = \{\mathbf{a} \in S \mid \mathbf{a} - \mathbf{b}
\in \mathcal{H}(S)\}$ relative to `b`, written without truncated subtraction as
`{a ∈ S | ∃ x ∈ gapSet C S, x + b = a}`. -/
def aperySet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (b : Fin p → ℕ) : Set (Fin p → ℕ) :=
  {a ∈ S | ∃ x ∈ gapSet C S, x + b = a}

/-- Membership in `aperySet C S b`. -/
lemma mem_aperySet_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {b a : Fin p → ℕ} :
    a ∈ aperySet C S b ↔ a ∈ S ∧ ∃ x ∈ gapSet C S, x + b = a :=
  Iff.rfl

/-- Coordinatewise subtraction characterization of `aperySet C S b`. -/
lemma mem_aperySet_iff_sub {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {b a : Fin p → ℕ} :
    a ∈ aperySet C S b ↔ a ∈ S ∧ b ≤ a ∧ natVecSub a b ∈ gapSet C S := by
  rw [mem_aperySet_iff]
  constructor
  · rintro ⟨haS, x, hx, hxb⟩
    have hbx : b + x = a := add_comm x b ▸ hxb
    exact ⟨haS, hbx ▸ le_self_add, natVecSub_eq_of_add_eq hbx ▸ hx⟩
  · rintro ⟨haS, hba, hx⟩
    refine ⟨haS, natVecSub a b, hx, ?_⟩
    ext i
    simp only [Pi.add_apply, natVecSub_apply]
    exact Nat.sub_add_cancel (hba i)

/-- The Apéry set `aperySet C S b` of any `C`-semigroup is finite. -/
theorem aperySet_finite {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (b : Fin p → ℕ) : (aperySet C S b).Finite := by
  have hfin : (gapSet C S).Finite := coe_gaps C S h ▸ (gaps C S h).finite_toSet
  exact (hfin.image fun x ↦ x + b).subset fun _ ha ↦ (mem_aperySet_iff.mp ha).2

/-- The finite Apéry set `aperySetFinset C S h b` of a `C`-semigroup. -/
noncomputable def aperySetFinset {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (h : IsCSemigroup C S) (b : Fin p → ℕ) : Finset (Fin p → ℕ) :=
  (aperySet_finite h b).toFinset

/-- Membership in `aperySetFinset C S h b`. -/
@[simp]
lemma mem_aperySetFinset_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {h : IsCSemigroup C S} {b a : Fin p → ℕ} :
    a ∈ aperySetFinset C S h b ↔ a ∈ aperySet C S b :=
  (aperySet_finite h b).mem_toFinset

/-- Coercion of `aperySetFinset C S h b` to a set equals `aperySet C S b`. -/
@[simp]
lemma coe_aperySetFinset {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (h : IsCSemigroup C S) (b : Fin p → ℕ) :
    (aperySetFinset C S h b : Set (Fin p → ℕ)) = aperySet C S b :=
  (aperySet_finite h b).coe_toFinset

/-- **Proposition 5** (`arXiv:2305.05044`, Section 2, pointwise equivalence): for `b ∈ S \ {0}`,
`x ∈ PF(S)` iff `x + b ∈ maximals_{≤_S} Ap(S, b)`. -/
theorem mem_pseudoFrobeniusSet_iff_add_mem_maximalsRelLe_aperySet {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (h : IsCSemigroup C S) {b : Fin p → ℕ}
    (hbS : b ∈ S) (hb0 : b ≠ 0) (x : Fin p → ℕ) :
    x ∈ pseudoFrobeniusSet C S ↔
      x + b ∈ maximalsRelLe (S : Set (Fin p → ℕ)) (aperySet C S b) := by
  rw [mem_pseudoFrobeniusSet_iff, mem_maximalsRelLe_iff, mem_aperySet_iff]
  constructor
  · rintro ⟨hx_gap, hxPF⟩
    refine ⟨⟨hxPF b hbS hb0, x, hx_gap, rfl⟩, fun a ha hrel ↦ ?_⟩
    obtain ⟨_, y, hy_gap, hya⟩ := mem_aperySet_iff.mp ha
    obtain ⟨s, hsS, hsum⟩ := relLe_iff.mp hrel
    have hxy : x + s = y := add_right_cancel (b := b) (by
      calc (x + s) + b = (x + b) + s := add_right_comm x s b
        _ = a := hsum
        _ = y + b := hya.symm)
    by_cases hs0 : s = 0
    · simpa [hs0] using hsum.symm
    · exact ((mem_gapSet_iff.mp hy_gap).2 (hxy ▸ hxPF s hsS hs0)).elim
  · rintro ⟨⟨hxbS, y, hy_gap, hyb⟩, hmax⟩
    have hx_gap : x ∈ gapSet C S := (add_right_cancel hyb) ▸ hy_gap
    refine ⟨hx_gap, fun s hsS hs0 ↦ ?_⟩
    by_contra hnotS
    have hxs_ap : (x + s) + b ∈ aperySet C S b :=
      mem_aperySet_iff.mpr ⟨add_right_comm x s b ▸ S.add_mem hxbS hsS, x + s,
        mem_gapSet_iff.mpr ⟨C.add_mem (mem_gapSet_iff.mp hx_gap).1 (h.le hsS), hnotS⟩, rfl⟩
    have hrel : relLe (S : Set (Fin p → ℕ)) (x + b) ((x + s) + b) :=
      relLe_iff.mpr ⟨s, hsS, add_right_comm x b s⟩
    exact hs0 (add_left_cancel (a := x) (add_right_cancel (hmax ((x + s) + b) hxs_ap hrel)))

/-- **Proposition 5** (`arXiv:2305.05044`, Section 2): for `b ∈ S \ {0}`,
`PF(S) = {a - b | a ∈ maximals_{≤_S} Ap(S, b)}`. -/
theorem pseudoFrobeniusSet_eq_apery_maximals {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) {b : Fin p → ℕ} (hbS : b ∈ S) (hb0 : b ≠ 0) :
    pseudoFrobeniusSet C S =
      (fun a ↦ natVecSub a b) '' maximalsRelLe (S : Set (Fin p → ℕ)) (aperySet C S b) := by
  ext x
  rw [Set.mem_image, mem_pseudoFrobeniusSet_iff_add_mem_maximalsRelLe_aperySet h hbS hb0]
  refine ⟨fun hxb ↦ ⟨x + b, hxb, natVecSub_eq_of_add_eq (add_comm b x)⟩, ?_⟩
  rintro ⟨a, ha_max, rfl⟩
  obtain ⟨_, y, _, hyb⟩ := mem_aperySet_iff.mp (mem_maximalsRelLe_iff.mp ha_max).1
  rwa [natVecSub_eq_of_add_eq (add_comm y b ▸ hyb), hyb]

/-- Dual image form of Proposition 5: `maximals_{≤_S} Ap(S, b) = (· + b) '' PF(S)`. -/
lemma maximalsRelLe_aperySet_eq_image {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) {b : Fin p → ℕ} (hbS : b ∈ S) (hb0 : b ≠ 0) :
    maximalsRelLe (S : Set (Fin p → ℕ)) (aperySet C S b) =
      (fun x ↦ x + b) '' pseudoFrobeniusSet C S := by
  ext a
  rw [Set.mem_image]
  refine ⟨fun ha ↦ ?_, fun ⟨x, hxPF, hx⟩ ↦
    hx ▸ (mem_pseudoFrobeniusSet_iff_add_mem_maximalsRelLe_aperySet h hbS hb0 x).mp hxPF⟩
  obtain ⟨_, x, _, hxb⟩ := mem_aperySet_iff.mp (mem_maximalsRelLe_iff.mp ha).1
  exact ⟨x, (mem_pseudoFrobeniusSet_iff_add_mem_maximalsRelLe_aperySet h hbS hb0 x).mpr
    (hxb ▸ ha), hxb⟩

/-- **Corollary 6** (`arXiv:2305.05044`, Section 2): for `b ∈ S \ {0}`, `S` is symmetric iff
`maximals_{≤_S} Ap(S, b) = {F(S) + b}`. -/
theorem isSymmetric_iff_maximalsRelLe_aperySet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty)
    {b : Fin p → ℕ} (hbS : b ∈ S) (hb0 : b ≠ 0) :
    IsSymmetric C S m ↔
      maximalsRelLe (S : Set (Fin p → ℕ)) (aperySet C S b) =
        {frobeniusVector C S h m hne + b} := by
  let f := frobeniusVector C S h m hne
  rw [isSymmetric_iff_pseudoFrobeniusSet_eq h m hne]
  refine ⟨fun hpf ↦ ?_, fun hmax ↦ ?_⟩
  · rw [maximalsRelLe_aperySet_eq_image h hbS hb0, hpf, Set.image_singleton]
  · rw [pseudoFrobeniusSet_eq_apery_maximals h hbS hb0, hmax, Set.image_singleton,
      natVecSub_eq_of_add_eq (add_comm b f)]

/-- **Corollary 7** (`arXiv:2305.05044`, Section 2): for `b ∈ S \ {0}`, `S` is pseudo-symmetric
iff `F(S) / 2 ∈ ℕ^p` (witnessed by `2 • half = F(S)`) and
`maximals_{≤_S} Ap(S, b) = {F(S) + b, F(S)/2 + b}`. -/
theorem isPseudoSymmetric_iff_maximalsRelLe_aperySet {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (h : IsCSemigroup C S) (m : MonomialOrder (Fin p))
    (hne : (gaps C S h).Nonempty) {b : Fin p → ℕ} (hbS : b ∈ S) (hb0 : b ≠ 0) :
    IsPseudoSymmetric C S m ↔
      ∃ half : Fin p → ℕ, 2 • half = frobeniusVector C S h m hne ∧
        maximalsRelLe (S : Set (Fin p → ℕ)) (aperySet C S b) =
          {frobeniusVector C S h m hne + b, half + b} := by
  let f := frobeniusVector C S h m hne
  rw [isPseudoSymmetric_iff_pseudoFrobeniusSet_eq h m hne]
  refine exists_congr fun half ↦ and_congr_right fun _ ↦ ⟨fun hpf ↦ ?_, fun hmax ↦ ?_⟩
  · rw [maximalsRelLe_aperySet_eq_image h hbS hb0, hpf, Set.image_pair]
  · rw [pseudoFrobeniusSet_eq_apery_maximals h hbS hb0, hmax, Set.image_pair,
      natVecSub_eq_of_add_eq (add_comm b f), natVecSub_eq_of_add_eq (add_comm b half)]

/-! ### Generalized Frobenius number and Corollaries 8 and 9 -/

/-- The generalized Frobenius number $\mathcal{F}(S) = \#I_S(F(S)) + g(S)$ of a
`C`-semigroup with nonempty gap set. -/
noncomputable def generalizedFrobeniusNumber {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty) : ℕ :=
  (idealBelowFinset C S (frobeniusVector C S h m hne)).card + genus C S h

/-- Definitional unfolding of `generalizedFrobeniusNumber`. -/
lemma generalizedFrobeniusNumber_def {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty) :
    generalizedFrobeniusNumber C S h m hne =
      (idealBelowFinset C S (frobeniusVector C S h m hne)).card + genus C S h :=
  rfl

/-- Upper bound `generalizedFrobeniusNumber C S h m hne ≤ 2 * genus C S h`. -/
theorem generalizedFrobeniusNumber_le_two_mul_genus {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty) :
    generalizedFrobeniusNumber C S h m hne ≤ 2 * genus C S h := by
  rw [generalizedFrobeniusNumber_def]
  have hle := card_idealBelow_le_genus h m hne
  omega

/-- **Corollary 8** (`arXiv:2305.05044`, Section 2): `S` is symmetric iff `2 * g(S) = F(S)`. -/
theorem isSymmetric_iff_two_mul_genus_eq {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty) :
    IsSymmetric C S m ↔ 2 * genus C S h = generalizedFrobeniusNumber C S h m hne := by
  rw [isSymmetric_iff_genus_eq_card_idealBelow h m hne, generalizedFrobeniusNumber_def]
  omega

/-- **Corollary 9** (`arXiv:2305.05044`, Section 2): `S` is pseudo-symmetric iff
`2 * g(S) = 1 + F(S)` and `F(S) / 2 ∈ ℕ^p` (witnessed by `∃ half, 2 • half = F(S)`). -/
theorem isPseudoSymmetric_iff_two_mul_genus_eq {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty) :
    IsPseudoSymmetric C S m ↔
      2 * genus C S h = 1 + generalizedFrobeniusNumber C S h m hne ∧
        ∃ half : Fin p → ℕ, 2 • half = frobeniusVector C S h m hne := by
  rw [isPseudoSymmetric_iff_genus_eq_one_add_card_idealBelow h m hne,
    generalizedFrobeniusNumber_def]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

end

end Papers.arxiv_2305_05044
