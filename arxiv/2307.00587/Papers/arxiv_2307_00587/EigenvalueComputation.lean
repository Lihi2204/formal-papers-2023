module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamar Friedmann, Phil Hanlon, Michelle L.
   Wachs, "A New Presentation for Specht Modules with Distinct Parts", arXiv:2307.00587,
   https://arxiv.org/abs/2307.00587, DOI: https://doi.org/10.37236/12554. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00587.SpechtVector

import Papers.arxiv_2307_00587.TwoColumnGarnirCoeff
import TauCeti.RepresentationTheory.FDRep.Endomorphism

/-!
# Eigenvalue Computation for the Two-Column Garnir Operator

For integers $i \le m \le n$, this file evaluates the basis coordinates of the Specht-summand
generator $r_t f_t v_T$ on all $n$-subsets intersecting $T = \{0, \dots, n - 1\}$ in size $n - m$,
computes $\langle \varphi(r_t f_t v_T), v_T \rangle = w_i = 1 - \binom{n - i}{m - i}(-1)^{m - i}$,
proves multiplicity-one uniqueness of each irreducible Specht summand inside $V_{n,m}$, and deduces
Theorem `eigens`: over any characteristic-zero field `k`, the Garnir operator $\varphi$ acts on the
unique irreducible subrepresentation of $V_{n,m}$ isomorphic to $S^{2^i 1^{n+m-2i}}_k$ as
multiplication by $w_i$.

## Main declarations

* `Papers.arxiv_2307_00587.eigSubsetOfInter`, `Papers.arxiv_2307_00587.coe_eigSubsetOfInter`:
  the $n$-subset $S(D) = D \cup (\mathrm{Fin}\,(n + m) \setminus T)$ for $D \subseteq T$ of
  cardinality $n - m$.
* `Papers.arxiv_2307_00587.basisCoeff_eigRfvT_eigSubsetOfInter`: exact coordinate formula
  $\langle r_t f_t v_T, v_{S(D)} \rangle$.
* `Papers.arxiv_2307_00587.basisCoeff_garnirMap_eigRfvT_T0`: evaluation
  $\langle \varphi(r_t f_t v_T), v_T \rangle = w_i$ for all $i \le m \le n$.
* `Papers.arxiv_2307_00587.eq_of_isIrreducible_of_iso_specht`: uniqueness of each irreducible
  subrepresentation of $V_{n,m}$ isomorphic to $S^{2^i 1^{n+m-2i}}_k$.
* `Papers.arxiv_2307_00587.garnirMap_eq_eigenvalue_smul`: Theorem `eigens`, showing that
  $\varphi$ acts by scalar multiplication by $w_i$ on $S^{2^i 1^{n+m-2i}}_k \le V_{n,m}$.

## Source correspondence

* `Papers.arxiv_2307_00587.basisCoeff_eigRfvT_eigSubsetOfInter`,
  `Papers.arxiv_2307_00587.basisCoeff_garnirMap_eigRfvT_T0`,
  `garnirMap_eq_eigenvalue_smul`: equations `\label{dsumeq}`, and Theorem `\label{eigens}` in
  `arXiv:2307.00587`.

## Formalization Notes

* None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_00587

open CategoryTheory TauCeti

/-! ## Subsets intersecting $T$ in cardinality $n - m$ -/

/-- For a subset $D \subseteq T = \{0, \dots, n - 1\}$ of cardinality $n - m$, the $n$-subset
$S(D) := D \cup (\mathrm{Fin}\,(n + m) \setminus T)$ intersecting $T$ in $D$. -/
def eigSubsetOfInter {n m : ℕ} (hm : m ≤ n) (D : Finset (Fin (n + m)))
    (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m) :
    {S : Finset (Fin (n + m)) // S.card = n} :=
  ⟨D ∪ (Finset.univ \ T0Finset n m), by
    have hdisj : Disjoint D (Finset.univ \ T0Finset n m) :=
      Finset.disjoint_left.mpr fun x hxD hxS ↦ (Finset.mem_sdiff.mp hxS).2 (hDsub hxD)
    rw [Finset.card_union_of_disjoint hdisj, hDcard,
      card_compl_finset rfl (card_T0Finset n m)]
    omega⟩

/-- The underlying `Finset` of `eigSubsetOfInter` is $D \cup (\mathrm{univ} \setminus T)$. -/
@[simp]
theorem coe_eigSubsetOfInter {n m : ℕ} (hm : m ≤ n) (D : Finset (Fin (n + m)))
    (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m) :
    (eigSubsetOfInter hm D hDsub hDcard : Finset (Fin (n + m))) =
      D ∪ (Finset.univ \ T0Finset n m) := by rfl

private theorem eigSubsetOfInter_inter_T0 {n m : ℕ} (hm : m ≤ n) (D : Finset (Fin (n + m)))
    (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m) :
    (eigSubsetOfInter hm D hDsub hDcard).1 ∩ T0Finset n m = D := by
  ext x
  simp only [coe_eigSubsetOfInter, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id (fun hn ↦ absurd h2 hn), fun hx ↦ ⟨Or.inl hx, hDsub hx⟩⟩

private theorem eq_eigSubsetOfInter_of_card_inter {n m : ℕ} (hm : m ≤ n)
    (S : {S : Finset (Fin (n + m)) // S.card = n})
    (hcard : (S.1 ∩ T0Finset n m).card = n - m) :
    S = eigSubsetOfInter hm (S.1 ∩ T0Finset n m) Finset.inter_subset_right hcard := by
  apply Subtype.ext
  rw [coe_eigSubsetOfInter]
  have hSdiff : (S.1 \ T0Finset n m).card = m := by
    have h := Finset.card_sdiff_add_card_inter S.1 (T0Finset n m)
    rw [S.2, hcard] at h
    omega
  have hsub : S.1 \ T0Finset n m ⊆ Finset.univ \ T0Finset n m := fun x hx ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
  have hcompl : S.1 \ T0Finset n m = Finset.univ \ T0Finset n m :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [hSdiff, card_compl_finset rfl (card_T0Finset n m)])
  rw [← hcompl]
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  by_cases hx : x ∈ T0Finset n m <;> tauto

/-! ## Unique contributing pair $(\alpha_0, \sigma_D)$ and sign computation -/

private def eigAlpha0Fun {n m i : ℕ} (_hm : m ≤ n) (hi : i ≤ m) (x : Fin (n + m)) : Fin (n + m) :=
  if h1 : (x : ℕ) < i then ⟨n + x.1, by omega⟩
  else if h2 : n ≤ (x : ℕ) ∧ (x : ℕ) < n + i then ⟨x.1 - n, by omega⟩
  else x

private theorem eigAlpha0Fun_involutive {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    (x : Fin (n + m)) : eigAlpha0Fun hm hi (eigAlpha0Fun hm hi x) = x := by
  dsimp only [eigAlpha0Fun]
  by_cases h1 : (x : ℕ) < i
  · have h1' : ¬ (n + x.1 < i) := by omega
    have h2' : n ≤ n + x.1 ∧ n + x.1 < n + i := by omega
    simp only [h1, ↓reduceDIte, h1', h2']
    exact Fin.ext (Nat.add_sub_cancel_left n x.1)
  · by_cases h2 : n ≤ (x : ℕ) ∧ (x : ℕ) < n + i
    · have h1' : (x.1 - n) < i := by omega
      have hstep : (if h : (x : ℕ) < i then (⟨n + x.1, by omega⟩ : Fin (n + m))
          else if h2' : n ≤ (x : ℕ) ∧ (x : ℕ) < n + i then ⟨x.1 - n, by omega⟩
          else x) = ⟨x.1 - n, by omega⟩ := by
        split_ifs
        rfl
      rw [hstep]
      simp only [h1', ↓reduceDIte]
      exact Fin.ext (Nat.add_sub_cancel' h2.1)
    · simp only [h1, h2, ↓reduceDIte]

private def eigAlpha0 {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) : Equiv.Perm (Fin (n + m)) where
  toFun := eigAlpha0Fun hm hi
  invFun := eigAlpha0Fun hm hi
  left_inv := eigAlpha0Fun_involutive hm hi
  right_inv := eigAlpha0Fun_involutive hm hi

private theorem eigAlpha0_lt_i {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) {x : Fin (n + m)}
    (hx : (x : ℕ) < i) : eigAlpha0 hm hi x = ⟨n + x.1, by omega⟩ := by
  change eigAlpha0Fun hm hi x = _
  simp [eigAlpha0Fun, hx]

private theorem eigAlpha0_mid {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) {x : Fin (n + m)}
    (hx1 : i ≤ (x : ℕ)) (hx2 : (x : ℕ) < n) : eigAlpha0 hm hi x = x := by
  change eigAlpha0Fun hm hi x = _
  have h1 : ¬ ((x : ℕ) < i) := by omega
  have h2 : ¬ (n ≤ (x : ℕ) ∧ (x : ℕ) < n + i) := by omega
  simp [eigAlpha0Fun, h1, h2]

private theorem eigAlpha0_col1_top {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) {x : Fin (n + m)}
    (hx1 : n ≤ (x : ℕ)) (hx2 : (x : ℕ) < n + i) : eigAlpha0 hm hi x = ⟨x.1 - n, by omega⟩ := by
  change eigAlpha0Fun hm hi x = _
  have h1 : ¬ ((x : ℕ) < i) := by omega
  have h2 : n ≤ (x : ℕ) ∧ (x : ℕ) < n + i := ⟨hx1, hx2⟩
  simp [eigAlpha0Fun, h1, h2]

private theorem eigAlpha0_tail {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) {x : Fin (n + m)}
    (hx : n + i ≤ (x : ℕ)) : eigAlpha0 hm hi x = x := by
  change eigAlpha0Fun hm hi x = _
  have h1 : ¬ ((x : ℕ) < i) := by omega
  have h2 : ¬ (n ≤ (x : ℕ) ∧ (x : ℕ) < n + i) := by omega
  simp [eigAlpha0Fun, h1, h2]

private theorem eigAlpha0_mem_eigRt {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) :
    eigAlpha0 hm hi ∈ eigRt hm hi := by
  rw [mem_eigRt_iff, mem_rowSubgroup_eigTableau_iff]
  intro x
  refine ⟨fun h1 ↦ Or.inr (by rw [eigAlpha0_lt_i hm hi h1]),
    fun h2 ↦ eigAlpha0_mid hm hi h2.1 h2.2,
    fun h3 ↦ Or.inr (by rw [eigAlpha0_col1_top hm hi h3.1 h3.2]),
    fun h4 ↦ eigAlpha0_tail hm hi h4⟩

private def eigMidFinset (n m i : ℕ) : Finset (Fin (n + m)) :=
  Finset.univ.filter fun x : Fin (n + m) ↦ i ≤ (x : ℕ) ∧ (x : ℕ) < n

private theorem mem_eigMidFinset {n m i : ℕ} {x : Fin (n + m)} :
    x ∈ eigMidFinset n m i ↔ i ≤ (x : ℕ) ∧ (x : ℕ) < n := by
  simp [eigMidFinset]

private theorem card_eigMidFinset {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) :
    (eigMidFinset n m i).card = n - i := by
  have heq : eigMidFinset n m i =
      Finset.univ.image fun k : Fin (n - i) ↦ (⟨i + k.1, by omega⟩ : Fin (n + m)) := by
    ext x
    simp only [mem_eigMidFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨x.1 - i, by omega⟩, Fin.ext (by dsimp; omega)⟩,
      fun ⟨k, hk⟩ ↦ by rw [← hk]; exact ⟨Nat.le_add_right i k.1, by have := k.2; dsimp; omega⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
    Finset.card_univ, Fintype.card_fin]

private theorem subset_eigMidFinset {n m i : ℕ} {D : Finset (Fin (n + m))}
    (hDsub : D ⊆ T0Finset n m) (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) :
    D ⊆ eigMidFinset n m i := fun d hd ↦
  mem_eigMidFinset.mpr ⟨hDge d hd, mem_T0Finset.mp (hDsub hd)⟩

private theorem card_sdiff_eigMidFinset {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    {D : Finset (Fin (n + m))} (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) :
    (eigMidFinset n m i \ D).card = m - i := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_eigMidFinset hDsub hDge),
    card_eigMidFinset hm hi, hDcard]
  omega

private noncomputable def eigSigmaDFun {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    (D : Finset (Fin (n + m))) (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) (x : Fin (n + m)) : Fin (n + m) :=
  if h1 : (x : ℕ) < i then x
  else if h2 : (x : ℕ) < i + (n - m) then
    D.orderEmbOfFin hDcard ⟨x.1 - i, by omega⟩
  else if h3 : (x : ℕ) < n then
    ⟨x.1 + m, by omega⟩
  else if h4 : (x : ℕ) < n + i then x
  else
    (eigMidFinset n m i \ D).orderEmbOfFin (card_sdiff_eigMidFinset hm hi hDsub hDcard hDge)
      ⟨x.1 - (n + i), by omega⟩

private theorem eigMidSdiff_orderEmbOfFin_range {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    {D : Finset (Fin (n + m))} (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) (k : Fin (m - i)) :
    i ≤ ((eigMidFinset n m i \ D).orderEmbOfFin
        (card_sdiff_eigMidFinset hm hi hDsub hDcard hDge) k : ℕ) ∧
      ((eigMidFinset n m i \ D).orderEmbOfFin
        (card_sdiff_eigMidFinset hm hi hDsub hDcard hDge) k : ℕ) < n :=
  mem_eigMidFinset.mp (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ _ k)).1

private theorem eigSigmaDFun_injective {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    (D : Finset (Fin (n + m))) (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) :
    Function.Injective (eigSigmaDFun hm hi D hDsub hDcard hDge) := by
  set f := eigSigmaDFun hm hi D hDsub hDcard hDge
  have hmemD : ∀ k : Fin (n - m), D.orderEmbOfFin hDcard k ∈ D :=
    Finset.orderEmbOfFin_mem D hDcard
  have hmemE : ∀ k : Fin (m - i),
      (eigMidFinset n m i \ D).orderEmbOfFin (card_sdiff_eigMidFinset hm hi hDsub hDcard hDge) k ∈
        eigMidFinset n m i \ D :=
    Finset.orderEmbOfFin_mem _ _
  have hrangeD : ∀ k : Fin (n - m),
      i ≤ (D.orderEmbOfFin hDcard k : ℕ) ∧ (D.orderEmbOfFin hDcard k : ℕ) < n := fun k ↦
    mem_eigMidFinset.mp (subset_eigMidFinset hDsub hDge (hmemD k))
  have hrangeE := eigMidSdiff_orderEmbOfFin_range hm hi hDsub hDcard hDge
  let blk : Fin (n + m) → ℕ := fun z ↦
    if (z : ℕ) < i then 0
    else if (z : ℕ) < i + (n - m) then 1
    else if (z : ℕ) < n then 2
    else if (z : ℕ) < n + i then 3
    else 4
  have hblk_val : ∀ z : Fin (n + m),
      (blk z = 0 → (f z : ℕ) < i) ∧
      (blk z = 1 → f z ∈ D ∧ i ≤ (f z : ℕ) ∧ (f z : ℕ) < n) ∧
      (blk z = 2 → n + i ≤ (f z : ℕ)) ∧
      (blk z = 3 → n ≤ (f z : ℕ) ∧ (f z : ℕ) < n + i) ∧
      (blk z = 4 → f z ∉ D ∧ i ≤ (f z : ℕ) ∧ (f z : ℕ) < n) := by
    intro z
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have hz : (z : ℕ) < i := by dsimp [blk] at h; split_ifs at h; omega
      simp [f, eigSigmaDFun, hz]
    · have hz1 : ¬ (z : ℕ) < i := by dsimp [blk] at h; split_ifs at h <;> omega
      have hz2 : (z : ℕ) < i + (n - m) := by dsimp [blk] at h; split_ifs at h <;> omega
      simp only [f, eigSigmaDFun, hz1, hz2, ↓reduceDIte]
      exact ⟨hmemD _, hrangeD _⟩
    · have hz1 : ¬ (z : ℕ) < i := by dsimp [blk] at h; split_ifs at h <;> omega
      have hz2 : ¬ (z : ℕ) < i + (n - m) := by dsimp [blk] at h; split_ifs at h <;> omega
      have hz3 : (z : ℕ) < n := by dsimp [blk] at h; split_ifs at h <;> omega
      simp only [f, eigSigmaDFun, hz1, hz2, hz3, ↓reduceDIte]
      change n + i ≤ z.1 + m; omega
    · have hz1 : ¬ (z : ℕ) < i := by dsimp [blk] at h; split_ifs at h <;> omega
      have hz2 : ¬ (z : ℕ) < i + (n - m) := by dsimp [blk] at h; split_ifs at h <;> omega
      have hz3 : ¬ (z : ℕ) < n := by dsimp [blk] at h; split_ifs at h <;> omega
      have hz4 : (z : ℕ) < n + i := by dsimp [blk] at h; split_ifs at h <;> omega
      simp only [f, eigSigmaDFun, hz1, hz2, hz3, hz4, ↓reduceDIte]
      exact ⟨Nat.le_of_not_lt hz3, trivial⟩
    · have hz1 : ¬ (z : ℕ) < i := by dsimp [blk] at h; split_ifs at h <;> omega
      have hz2 : ¬ (z : ℕ) < i + (n - m) := by dsimp [blk] at h; split_ifs at h <;> omega
      have hz3 : ¬ (z : ℕ) < n := by dsimp [blk] at h; split_ifs at h <;> omega
      have hz4 : ¬ (z : ℕ) < n + i := by dsimp [blk] at h; split_ifs at h <;> omega
      simp only [f, eigSigmaDFun, hz1, hz2, hz3, hz4, ↓reduceDIte]
      exact ⟨(Finset.mem_sdiff.mp (hmemE _)).2, hrangeE _⟩
  intro x y hxy
  have hblk_eq : blk x = blk y := by
    have hbx := hblk_val x; have hby := hblk_val y
    have hlt5 : ∀ z, blk z = 0 ∨ blk z = 1 ∨ blk z = 2 ∨ blk z = 3 ∨ blk z = 4 := fun z ↦ by
      dsimp [blk]; split_ifs <;> simp
    rcases hlt5 x with hx | hx | hx | hx | hx <;> rcases hlt5 y with hy | hy | hy | hy | hy
    · rw [hx, hy]
    · exfalso; have hx' := hbx.1 hx; obtain ⟨_, h1, _⟩ := hby.2.1 hy; rw [hxy] at hx'; omega
    · exfalso; have hx' := hbx.1 hx; have hy' := hby.2.2.1 hy; rw [hxy] at hx'; omega
    · exfalso; have hx' := hbx.1 hx; obtain ⟨h1, _⟩ := hby.2.2.2.1 hy; rw [hxy] at hx'; omega
    · exfalso; have hx' := hbx.1 hx; obtain ⟨_, h1, _⟩ := hby.2.2.2.2 hy; rw [hxy] at hx'; omega
    · exfalso; obtain ⟨_, h1, _⟩ := hbx.2.1 hx; have hy' := hby.1 hy; rw [hxy] at h1; omega
    · rw [hx, hy]
    · exfalso; obtain ⟨_, _, h2⟩ := hbx.2.1 hx; have hy' := hby.2.2.1 hy; rw [hxy] at h2; omega
    · exfalso; obtain ⟨_, _, h2⟩ := hbx.2.1 hx; obtain ⟨h1, _⟩ := hby.2.2.2.1 hy
      rw [hxy] at h2; omega
    · exfalso; obtain ⟨h1, _, _⟩ := hbx.2.1 hx; obtain ⟨h2, _, _⟩ := hby.2.2.2.2 hy
      rw [hxy] at h1; exact h2 h1
    · exfalso; have hx' := hbx.2.2.1 hx; have hy' := hby.1 hy; rw [hxy] at hx'; omega
    · exfalso; have hx' := hbx.2.2.1 hx; obtain ⟨_, _, h2⟩ := hby.2.1 hy; rw [hxy] at hx'; omega
    · rw [hx, hy]
    · exfalso; have hx' := hbx.2.2.1 hx; obtain ⟨_, h2⟩ := hby.2.2.2.1 hy; rw [hxy] at hx'; omega
    · exfalso; have hx' := hbx.2.2.1 hx; obtain ⟨_, _, h2⟩ := hby.2.2.2.2 hy; rw [hxy] at hx'; omega
    · exfalso; obtain ⟨h1, _⟩ := hbx.2.2.2.1 hx; have hy' := hby.1 hy; rw [hxy] at h1; omega
    · exfalso; obtain ⟨h1, _⟩ := hbx.2.2.2.1 hx; obtain ⟨_, _, h2⟩ := hby.2.1 hy
      rw [hxy] at h1; omega
    · exfalso; obtain ⟨_, h2⟩ := hbx.2.2.2.1 hx; have hy' := hby.2.2.1 hy; rw [hxy] at h2; omega
    · rw [hx, hy]
    · exfalso; obtain ⟨h1, _⟩ := hbx.2.2.2.1 hx; obtain ⟨_, _, h2⟩ := hby.2.2.2.2 hy
      rw [hxy] at h1; omega
    · exfalso; obtain ⟨_, h1, _⟩ := hbx.2.2.2.2 hx; have hy' := hby.1 hy; rw [hxy] at h1; omega
    · exfalso; obtain ⟨h1, _, _⟩ := hbx.2.2.2.2 hx; obtain ⟨h2, _, _⟩ := hby.2.1 hy
      rw [hxy] at h1; exact h1 h2
    · exfalso; obtain ⟨_, _, h2⟩ := hbx.2.2.2.2 hx; have hy' := hby.2.2.1 hy; rw [hxy] at h2; omega
    · exfalso; obtain ⟨_, _, h2⟩ := hbx.2.2.2.2 hx; obtain ⟨h1, _⟩ := hby.2.2.2.1 hy
      rw [hxy] at h2; omega
    · rw [hx, hy]
  dsimp only [blk] at hblk_eq
  dsimp only [f, eigSigmaDFun] at hxy
  by_cases hx1 : (x : ℕ) < i
  · have hy1 : (y : ℕ) < i := by split_ifs at hblk_eq; omega
    simp only [hx1, hy1, ↓reduceDIte] at hxy; exact hxy
  · by_cases hx2 : (x : ℕ) < i + (n - m)
    · have hy1 : ¬ (y : ℕ) < i := by split_ifs at hblk_eq <;> omega
      have hy2 : (y : ℕ) < i + (n - m) := by split_ifs at hblk_eq <;> omega
      simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
      have h := (D.orderEmbOfFin hDcard).injective hxy
      have hv := congrArg Fin.val h; dsimp at hv
      exact Fin.ext (by omega)
    · by_cases hx3 : (x : ℕ) < n
      · have hy1 : ¬ (y : ℕ) < i := by split_ifs at hblk_eq <;> omega
        have hy2 : ¬ (y : ℕ) < i + (n - m) := by split_ifs at hblk_eq <;> omega
        have hy3 : (y : ℕ) < n := by split_ifs at hblk_eq <;> omega
        simp only [hx1, hx2, hx3, hy1, hy2, hy3, ↓reduceDIte] at hxy
        have hv := congrArg Fin.val hxy; dsimp at hv
        exact Fin.ext (by omega)
      · by_cases hx4 : (x : ℕ) < n + i
        · have hy1 : ¬ (y : ℕ) < i := by split_ifs at hblk_eq <;> omega
          have hy2 : ¬ (y : ℕ) < i + (n - m) := by split_ifs at hblk_eq <;> omega
          have hy3 : ¬ (y : ℕ) < n := by split_ifs at hblk_eq <;> omega
          have hy4 : (y : ℕ) < n + i := by split_ifs at hblk_eq <;> omega
          simp only [hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4, ↓reduceDIte] at hxy
          exact hxy
        · have hy1 : ¬ (y : ℕ) < i := by split_ifs at hblk_eq <;> omega
          have hy2 : ¬ (y : ℕ) < i + (n - m) := by split_ifs at hblk_eq <;> omega
          have hy3 : ¬ (y : ℕ) < n := by split_ifs at hblk_eq <;> omega
          have hy4 : ¬ (y : ℕ) < n + i := by split_ifs at hblk_eq <;> omega
          simp only [hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4, ↓reduceDIte] at hxy
          have h := ((eigMidFinset n m i \ D).orderEmbOfFin
            (card_sdiff_eigMidFinset hm hi hDsub hDcard hDge)).injective hxy
          have hv := congrArg Fin.val h; dsimp at hv
          exact Fin.ext (by omega)

private noncomputable def eigSigmaD {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    (D : Finset (Fin (n + m))) (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) : Equiv.Perm (Fin (n + m)) :=
  Equiv.ofBijective (eigSigmaDFun hm hi D hDsub hDcard hDge)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨eigSigmaDFun_injective hm hi D hDsub hDcard hDge, rfl⟩)

private theorem eigSigmaD_block1 {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    {D : Finset (Fin (n + m))} (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) {x : Fin (n + m)} (hx : (x : ℕ) < i) :
    eigSigmaD hm hi D hDsub hDcard hDge x = x := by
  change eigSigmaDFun hm hi D hDsub hDcard hDge x = x
  simp [eigSigmaDFun, hx]

private theorem eigSigmaD_block2 {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    {D : Finset (Fin (n + m))} (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) {x : Fin (n + m)}
    (hx1 : i ≤ (x : ℕ)) (hx2 : (x : ℕ) < i + (n - m)) :
    eigSigmaD hm hi D hDsub hDcard hDge x = D.orderEmbOfFin hDcard ⟨x.1 - i, by omega⟩ := by
  change eigSigmaDFun hm hi D hDsub hDcard hDge x = _
  have h1 : ¬ ((x : ℕ) < i) := by omega
  simp [eigSigmaDFun, h1, hx2]

private theorem eigSigmaD_block3 {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    {D : Finset (Fin (n + m))} (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) {x : Fin (n + m)}
    (hx1 : i + (n - m) ≤ (x : ℕ)) (hx2 : (x : ℕ) < n) :
    eigSigmaD hm hi D hDsub hDcard hDge x = ⟨x.1 + m, by omega⟩ := by
  change eigSigmaDFun hm hi D hDsub hDcard hDge x = _
  have h1 : ¬ ((x : ℕ) < i) := by omega
  have h2 : ¬ ((x : ℕ) < i + (n - m)) := by omega
  simp [eigSigmaDFun, h1, h2, hx2]

private theorem eigSigmaD_block4 {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    {D : Finset (Fin (n + m))} (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) {x : Fin (n + m)}
    (hx1 : n ≤ (x : ℕ)) (hx2 : (x : ℕ) < n + i) :
    eigSigmaD hm hi D hDsub hDcard hDge x = x := by
  change eigSigmaDFun hm hi D hDsub hDcard hDge x = _
  have h1 : ¬ ((x : ℕ) < i) := by omega
  have h2 : ¬ ((x : ℕ) < i + (n - m)) := by omega
  have h3 : ¬ ((x : ℕ) < n) := by omega
  simp [eigSigmaDFun, h1, h2, h3, hx2]

private theorem eigSigmaD_block5 {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    {D : Finset (Fin (n + m))} (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) {x : Fin (n + m)} (hx : n + i ≤ (x : ℕ)) :
    eigSigmaD hm hi D hDsub hDcard hDge x =
      (eigMidFinset n m i \ D).orderEmbOfFin (card_sdiff_eigMidFinset hm hi hDsub hDcard hDge)
        ⟨x.1 - (n + i), by omega⟩ := by
  change eigSigmaDFun hm hi D hDsub hDcard hDge x = _
  have h1 : ¬ ((x : ℕ) < i) := by omega
  have h2 : ¬ ((x : ℕ) < i + (n - m)) := by omega
  have h3 : ¬ ((x : ℕ) < n) := by omega
  have h4 : ¬ ((x : ℕ) < n + i) := by omega
  simp [eigSigmaDFun, h1, h2, h3, h4]

private theorem eigSigmaD_mem_eigFt {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    {D : Finset (Fin (n + m))} (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) :
    eigSigmaD hm hi D hDsub hDcard hDge ∈ eigFt n m i := by
  rw [mem_eigFt_iff]
  have hrangeD : ∀ k : Fin (n - m),
      i ≤ (D.orderEmbOfFin hDcard k : ℕ) ∧ (D.orderEmbOfFin hDcard k : ℕ) < n := fun k ↦
    mem_eigMidFinset.mp (subset_eigMidFinset hDsub hDge (Finset.orderEmbOfFin_mem D hDcard k))
  refine ⟨fun x h1 h2 ↦ eigSigmaD_block4 hm hi hDsub hDcard hDge h1 h2, ?_, ?_⟩
  · intro x y hxy hyn
    have hxlt : (x : ℕ) < (y : ℕ) := hxy
    by_cases hx1 : (x : ℕ) < i
    · rw [eigSigmaD_block1 hm hi hDsub hDcard hDge hx1]
      by_cases hy1 : (y : ℕ) < i
      · rw [eigSigmaD_block1 hm hi hDsub hDcard hDge hy1]; exact hxy
      · by_cases hy2 : (y : ℕ) < i + (n - m)
        · rw [eigSigmaD_block2 hm hi hDsub hDcard hDge (by omega) hy2]
          exact Fin.lt_def.mpr (by have := (hrangeD ⟨y.1 - i, by omega⟩).1; omega)
        · rw [eigSigmaD_block3 hm hi hDsub hDcard hDge (by omega) hyn]
          exact Fin.lt_def.mpr (by dsimp; omega)
    · by_cases hx2 : (x : ℕ) < i + (n - m)
      · rw [eigSigmaD_block2 hm hi hDsub hDcard hDge (by omega) hx2]
        by_cases hy2 : (y : ℕ) < i + (n - m)
        · rw [eigSigmaD_block2 hm hi hDsub hDcard hDge (by omega) hy2]
          exact (D.orderEmbOfFin hDcard).lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))
        · rw [eigSigmaD_block3 hm hi hDsub hDcard hDge (by omega) hyn]
          exact Fin.lt_def.mpr (by have := (hrangeD ⟨x.1 - i, by omega⟩).2; dsimp; omega)
      · rw [eigSigmaD_block3 hm hi hDsub hDcard hDge (by omega) (by omega),
          eigSigmaD_block3 hm hi hDsub hDcard hDge (by omega) hyn]
        exact Fin.lt_def.mpr (by dsimp; omega)
  · intro x y hx hxy
    rw [eigSigmaD_block5 hm hi hDsub hDcard hDge hx,
      eigSigmaD_block5 hm hi hDsub hDcard hDge (by omega)]
    exact ((eigMidFinset n m i \ D).orderEmbOfFin _).lt_iff_lt.mpr
      (Fin.lt_def.mpr (by dsimp; omega))

private theorem image_eigAlpha0_mul_eigSigmaD {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    {D : Finset (Fin (n + m))} (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) :
    (T0Finset n m).image (eigAlpha0 hm hi * eigSigmaD hm hi D hDsub hDcard hDge) =
      D ∪ (Finset.univ \ T0Finset n m) := by
  ext y
  simp only [Finset.mem_image, mem_T0Finset, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨x, hxn, rfl⟩
    by_cases hx1 : (x : ℕ) < i
    · right
      rw [eigSigmaD_block1 hm hi hDsub hDcard hDge hx1, eigAlpha0_lt_i hm hi hx1]
      dsimp; omega
    · by_cases hx2 : (x : ℕ) < i + (n - m)
      · left
        rw [eigSigmaD_block2 hm hi hDsub hDcard hDge (by omega) hx2]
        have hd := Finset.orderEmbOfFin_mem D hDcard ⟨x.1 - i, by omega⟩
        have hdm := mem_eigMidFinset.mp (subset_eigMidFinset hDsub hDge hd)
        rwa [eigAlpha0_mid hm hi hdm.1 hdm.2]
      · right
        rw [eigSigmaD_block3 hm hi hDsub hDcard hDge (by omega) hxn,
          eigAlpha0_tail hm hi (by dsimp; omega)]
        dsimp; omega
  · rintro (hyD | hyn)
    · let k := (D.orderIsoOfFin hDcard).symm ⟨y, hyD⟩
      refine ⟨⟨i + k.1, by omega⟩, by dsimp; omega, ?_⟩
      rw [eigSigmaD_block2 hm hi hDsub hDcard hDge (Nat.le_add_right i k.1)
        (Nat.add_lt_add_left k.2 i)]
      have hsub : (⟨i + k.1 - i, by omega⟩ : Fin (n - m)) = k := Fin.ext (by dsimp; omega)
      rw [hsub]
      have hy_eq : D.orderEmbOfFin hDcard k = y := by
        simp [k, ← Finset.coe_orderIsoOfFin_apply]
      rw [hy_eq]
      have hdm := mem_eigMidFinset.mp (subset_eigMidFinset hDsub hDge hyD)
      exact eigAlpha0_mid hm hi hdm.1 hdm.2
    · by_cases hy1 : (y : ℕ) < n + i
      · refine ⟨⟨y.1 - n, by omega⟩, by dsimp; omega, ?_⟩
        rw [eigSigmaD_block1 hm hi hDsub hDcard hDge (by dsimp; omega),
          eigAlpha0_lt_i hm hi (by dsimp; omega)]
        exact Fin.ext (by dsimp; omega)
      · refine ⟨⟨y.1 - m, by omega⟩, by dsimp; omega, ?_⟩
        rw [eigSigmaD_block3 hm hi hDsub hDcard hDge (by dsimp; omega) (by dsimp; omega),
          eigAlpha0_tail hm hi (by dsimp; omega)]
        exact Fin.ext (by dsimp; omega)

private theorem eq_eigAlpha0_and_ge_of_image_eq {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    {D : Finset (Fin (n + m))} {α σ : Equiv.Perm (Fin (n + m))}
    (hα : α ∈ eigRt hm hi) (hσ : σ ∈ eigFt n m i)
    (himg : (T0Finset n m).image (α * σ) = D ∪ (Finset.univ \ T0Finset n m)) :
    α = eigAlpha0 hm hi ∧ ∀ d ∈ D, i ≤ (d : ℕ) := by
  have hαR := (mem_rowSubgroup_eigTableau_iff hm hi α).mp ((mem_eigRt_iff hm hi α).mp hα)
  have hσF := (mem_eigFt_iff σ).mp hσ
  have htop : ∀ x : Fin (n + m), n ≤ (x : ℕ) → (x : ℕ) < n + i →
      (α x : ℕ) = x.1 - n ∧ α x ∉ D := by
    intro x hx1 hx2
    have hnot : (α * σ) x ∉ (T0Finset n m).image (α * σ) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      have heq := (α * σ).injective hyx
      rw [heq, mem_T0Finset] at hy
      omega
    rw [himg, Finset.mem_union, Finset.mem_sdiff, mem_T0Finset] at hnot
    push Not at hnot
    rw [Equiv.Perm.mul_apply, hσF.1 x hx1 hx2] at hnot
    have hlt : (α x : ℕ) < n := hnot.2 (Finset.mem_univ _)
    rcases (hαR x).2.2.1 ⟨hx1, hx2⟩ with heq | heq
    · omega
    · exact ⟨heq, hnot.1⟩
  have hlt_i : ∀ x : Fin (n + m), (x : ℕ) < i → (α x : ℕ) = n + x.1 := by
    intro x hx
    rcases (hαR x).1 hx with heq | heq
    · exfalso
      have hnx : α ⟨n + x.1, by omega⟩ = x :=
        Fin.ext ((htop ⟨n + x.1, by omega⟩ (Nat.le_add_right n x.1) (by dsimp; omega)).1.trans
          (by dsimp; omega))
      have hinj := α.injective (hnx.trans (Fin.ext heq.symm))
      have hv := congrArg Fin.val hinj
      dsimp at hv
      omega
    · exact heq
  refine ⟨Equiv.ext fun x ↦ ?_, fun d hd ↦ ?_⟩
  · by_cases h1 : (x : ℕ) < i
    · rw [eigAlpha0_lt_i hm hi h1]
      exact Fin.ext (hlt_i x h1)
    · by_cases h2 : (x : ℕ) < n
      · rw [eigAlpha0_mid hm hi (by omega) h2]
        exact (hαR x).2.1 ⟨by omega, h2⟩
      · by_cases h3 : (x : ℕ) < n + i
        · rw [eigAlpha0_col1_top hm hi (by omega) h3]
          exact Fin.ext (htop x (by omega) h3).1
        · rw [eigAlpha0_tail hm hi (by omega)]
          exact (hαR x).2.2.2 (by omega)
  · by_contra hlt
    have hd_lt : (d : ℕ) < i := by omega
    have hnx := htop ⟨n + d.1, by omega⟩ (Nat.le_add_right n d.1) (by dsimp; omega)
    have heq : α ⟨n + d.1, by omega⟩ = d := Fin.ext (hnx.1.trans (by dsimp; omega))
    exact hnx.2 (heq.symm ▸ hd)

private theorem eq_eigSigmaD_of_image_eq {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    {D : Finset (Fin (n + m))} (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) {σ : Equiv.Perm (Fin (n + m))} (hσ : σ ∈ eigFt n m i)
    (himg : (T0Finset n m).image (eigAlpha0 hm hi * σ) = D ∪ (Finset.univ \ T0Finset n m)) :
    σ = eigSigmaD hm hi D hDsub hDcard hDge := by
  set α₀ := eigAlpha0 hm hi
  set σ₀ := eigSigmaD hm hi D hDsub hDcard hDge
  have hσ₀F := (mem_eigFt_iff σ₀).mp (eigSigmaD_mem_eigFt hm hi hDsub hDcard hDge)
  have hσF := (mem_eigFt_iff σ).mp hσ
  have himg_eq : (T0Finset n m).image σ = (T0Finset n m).image σ₀ := by
    have h1 : (T0Finset n m).image (α₀ * σ) = (T0Finset n m).image (α₀ * σ₀) :=
      himg.trans (image_eigAlpha0_mul_eigSigmaD hm hi hDsub hDcard hDge).symm
    have h2 := congrArg (Finset.image ⇑(α₀⁻¹)) h1
    simp only [Finset.image_image] at h2
    have hcomp : ∀ π : Equiv.Perm (Fin (n + m)), (⇑(Equiv.symm α₀) ∘ ⇑α₀ ∘ ⇑π) = ⇑π := fun π ↦ by
      ext x; simp
    simpa [hcomp] using h2
  set A := (T0Finset n m).image σ₀
  have hAcard : A.card = n := by
    rw [Finset.card_image_of_injective _ σ₀.injective, card_T0Finset]
  have hEqA : ∀ r : Fin n, σ (Fin.castAdd m r) = σ₀ (Fin.castAdd m r) := fun r ↦ by
    have hmem1 : ∀ a : Fin n, σ (Fin.castAdd m a) ∈ A := fun a ↦ by
      rw [← himg_eq]
      exact Finset.mem_image_of_mem σ (mem_T0Finset.mpr a.2)
    have hmem2 : ∀ a : Fin n, σ₀ (Fin.castAdd m a) ∈ A := fun a ↦
      Finset.mem_image_of_mem σ₀ (mem_T0Finset.mpr a.2)
    have hu1 := congrFun (Finset.orderEmbOfFin_unique hAcard hmem1
      (fun a b hab ↦ hσF.2.1 _ _ hab b.2)) r
    have hu2 := congrFun (Finset.orderEmbOfFin_unique hAcard hmem2
      (fun a b hab ↦ hσ₀F.2.1 _ _ hab b.2)) r
    exact hu1.trans hu2.symm
  let U : Finset (Fin (n + m)) := Finset.univ.filter fun x : Fin (n + m) ↦ n + i ≤ (x : ℕ)
  set B := U.image σ₀
  have hUcard : U.card = m - i := by
    have heq : U = Finset.univ.image fun c : Fin (m - i) ↦
        (⟨n + i + c.1, by omega⟩ : Fin (n + m)) := by
      ext x
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hx ↦ ⟨⟨x.1 - (n + i), by omega⟩, Fin.ext (by dsimp; omega)⟩,
        fun ⟨c, hc⟩ ↦ by rw [← hc]; exact Nat.le_add_right (n + i) c.1⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
      Finset.card_univ, Fintype.card_fin]
  have hBcard : B.card = m - i := by
    rw [Finset.card_image_of_injective _ σ₀.injective, hUcard]
  have hEqB : ∀ c : Fin (m - i),
      σ ⟨n + i + c.1, by omega⟩ = σ₀ ⟨n + i + c.1, by omega⟩ := fun c ↦ by
    have hmem1 : ∀ a : Fin (m - i), σ ⟨n + i + a.1, by omega⟩ ∈ B := fun a ↦ by
      set y := σ ⟨n + i + a.1, by omega⟩
      refine Finset.mem_image.mpr ⟨σ₀⁻¹ y, ?_, by simp⟩
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hlt
      by_cases h1 : (σ₀⁻¹ y : ℕ) < n
      · have hcast : Fin.castAdd m ⟨(σ₀⁻¹ y : ℕ), h1⟩ = σ₀⁻¹ y := Fin.ext rfl
        have h0 : σ (σ₀⁻¹ y) = y := by
          have h0' := hEqA ⟨(σ₀⁻¹ y : ℕ), h1⟩
          rw [hcast, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h0'
          exact h0'
        have hinj : (σ₀⁻¹ y : ℕ) = n + i + a.1 :=
          congrArg Fin.val (σ.injective h0)
        omega
      · have hfix : y = σ₀⁻¹ y := by
          have hfix' := hσ₀F.1 (σ₀⁻¹ y) (by omega) (by omega)
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hfix'
          exact hfix'
        have hfix' : σ y = y := hσF.1 y (by rw [hfix]; omega) (by rw [hfix]; omega)
        have hinj : (y : ℕ) = n + i + a.1 := congrArg Fin.val (σ.injective hfix')
        rw [hfix] at hinj
        omega
    have hmem2 : ∀ a : Fin (m - i), σ₀ ⟨n + i + a.1, by omega⟩ ∈ B := fun a ↦
      Finset.mem_image_of_mem σ₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩)
    have hu1 := congrFun (Finset.orderEmbOfFin_unique hBcard hmem1
      (fun a b hab ↦ hσF.2.2 _ _ (Nat.le_add_right _ _)
        (Fin.lt_def.mpr (Nat.add_lt_add_left hab (n + i))))) c
    have hu2 := congrFun (Finset.orderEmbOfFin_unique hBcard hmem2
      (fun a b hab ↦ hσ₀F.2.2 _ _ (Nat.le_add_right _ _)
        (Fin.lt_def.mpr (Nat.add_lt_add_left hab (n + i))))) c
    exact hu1.trans hu2.symm
  ext x
  by_cases h1 : (x : ℕ) < n
  · exact congrArg Fin.val (hEqA ⟨x.1, h1⟩)
  · by_cases h2 : (x : ℕ) < n + i
    · rw [hσF.1 x (by omega) h2, hσ₀F.1 x (by omega) h2]
    · have hx : (⟨n + i + (x.1 - (n + i)), by omega⟩ : Fin (n + m)) = x :=
        Fin.ext (by dsimp; omega)
      have hb := hEqB ⟨x.1 - (n + i), by omega⟩
      rw [hx] at hb
      exact congrArg Fin.val hb

private theorem invCount_eigAlpha0_mul_eigSigmaD_col0 {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    {D : Finset (Fin (n + m))} (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) :
    invCount (fun r : Fin n ↦
        ((eigAlpha0 hm hi * eigSigmaD hm hi D hDsub hDcard hDge) (Fin.castAdd m r) : ℕ)) =
      i * (n - m) := by
  set f : Fin n → ℕ := fun r ↦
    ((eigAlpha0 hm hi * eigSigmaD hm hi D hDsub hDcard hDge) (Fin.castAdd m r) : ℕ)
  have hf1 : ∀ r : Fin n, (r : ℕ) < i → f r = n + r.1 := fun r hr ↦ by
    change ((eigAlpha0 hm hi (eigSigmaD hm hi D hDsub hDcard hDge (Fin.castAdd m r))) : ℕ) = _
    rw [eigSigmaD_block1 hm hi hDsub hDcard hDge hr, eigAlpha0_lt_i hm hi hr]
    rfl
  have hf2 : ∀ (r : Fin n) (hr1 : i ≤ (r : ℕ)) (hr2 : (r : ℕ) < i + (n - m)),
      f r = (D.orderEmbOfFin hDcard ⟨r.1 - i, by omega⟩ : ℕ) := fun r hr1 hr2 ↦ by
    change ((eigAlpha0 hm hi (eigSigmaD hm hi D hDsub hDcard hDge (Fin.castAdd m r))) : ℕ) = _
    rw [eigSigmaD_block2 hm hi hDsub hDcard hDge hr1 hr2]
    simp only [Fin.val_castAdd]
    have hd := mem_eigMidFinset.mp (subset_eigMidFinset hDsub hDge
      (Finset.orderEmbOfFin_mem D hDcard ⟨r.1 - i, by omega⟩))
    rw [eigAlpha0_mid hm hi hd.1 hd.2]
  have hf3 : ∀ r : Fin n, i + (n - m) ≤ (r : ℕ) → f r = r.1 + m := fun r hr ↦ by
    change ((eigAlpha0 hm hi (eigSigmaD hm hi D hDsub hDcard hDge (Fin.castAdd m r))) : ℕ) = _
    rw [eigSigmaD_block3 hm hi hDsub hDcard hDge hr r.2, eigAlpha0_tail hm hi (by dsimp; omega)]
    rfl
  have hrangeD : ∀ k : Fin (n - m),
      i ≤ (D.orderEmbOfFin hDcard k : ℕ) ∧ (D.orderEmbOfFin hDcard k : ℕ) < n := fun k ↦
    mem_eigMidFinset.mp (subset_eigMidFinset hDsub hDge (Finset.orderEmbOfFin_mem D hDcard k))
  rw [invCount_def]
  have hbij :
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2 ∧ f p.2 < f p.1).card =
        (Finset.univ : Finset (Fin i × Fin (n - m))).card := by
    refine Finset.card_bij
      (fun p hp ↦
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2.1
        have hinv : f p.2 < f p.1 := (Finset.mem_filter.mp hp).2.2
        have h1 : (p.1 : ℕ) < i := by
          by_contra hge
          by_cases hp1 : (p.1 : ℕ) < i + (n - m)
          · by_cases hp2 : (p.2 : ℕ) < i + (n - m)
            · rw [hf2 p.1 (by omega) hp1, hf2 p.2 (by omega) hp2] at hinv
              have hmono : D.orderEmbOfFin hDcard ⟨p.1.1 - i, by omega⟩ <
                  D.orderEmbOfFin hDcard ⟨p.2.1 - i, by omega⟩ :=
                (D.orderEmbOfFin hDcard).lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))
              exact Nat.lt_asymm hinv hmono
            · rw [hf2 p.1 (by omega) hp1, hf3 p.2 (by omega)] at hinv
              have := (hrangeD ⟨p.1.1 - i, by omega⟩).2
              omega
          · rw [hf3 p.1 (by omega), hf3 p.2 (by omega)] at hinv
            omega
        have h2 : i ≤ (p.2 : ℕ) ∧ (p.2 : ℕ) < i + (n - m) := by
          by_contra hnot
          by_cases hp2 : (p.2 : ℕ) < i
          · rw [hf1 p.1 h1, hf1 p.2 hp2] at hinv; omega
          · rw [hf1 p.1 h1, hf3 p.2 (by omega)] at hinv; omega
        (⟨p.1.1, h1⟩, ⟨p.2.1 - i, by omega⟩))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h
      have hfst := congrArg (fun q : Fin i × Fin (n - m) ↦ q.1.1) h
      have hsnd := congrArg (fun q : Fin i × Fin (n - m) ↦ q.2.1) h
      dsimp at hfst hsnd
      have hp1_1 : (p₁.1 : ℕ) < i := by
        by_contra hge
        have hlt := (Finset.mem_filter.mp hp₁).2.1
        have hinv := (Finset.mem_filter.mp hp₁).2.2
        by_cases h2 : (p₁.1 : ℕ) < i + (n - m)
        · by_cases h3 : (p₁.2 : ℕ) < i + (n - m)
          · rw [hf2 p₁.1 (by omega) h2, hf2 p₁.2 (by omega) h3] at hinv
            have hmono := (D.orderEmbOfFin hDcard).lt_iff_lt.mpr
              (show (⟨p₁.1.1 - i, by omega⟩ : Fin (n - m)) < ⟨p₁.2.1 - i, by omega⟩ from
                Fin.lt_def.mpr (by dsimp; omega))
            exact Nat.lt_asymm hinv hmono
          · rw [hf2 p₁.1 (by omega) h2, hf3 p₁.2 (by omega)] at hinv
            have := (hrangeD ⟨p₁.1.1 - i, by omega⟩).2; omega
        · rw [hf3 p₁.1 (by omega), hf3 p₁.2 (by omega)] at hinv; omega
      have hp2_1 : (p₂.1 : ℕ) < i := by
        by_contra hge
        have hlt := (Finset.mem_filter.mp hp₂).2.1
        have hinv := (Finset.mem_filter.mp hp₂).2.2
        by_cases h2 : (p₂.1 : ℕ) < i + (n - m)
        · by_cases h3 : (p₂.2 : ℕ) < i + (n - m)
          · rw [hf2 p₂.1 (by omega) h2, hf2 p₂.2 (by omega) h3] at hinv
            have hmono := (D.orderEmbOfFin hDcard).lt_iff_lt.mpr
              (show (⟨p₂.1.1 - i, by omega⟩ : Fin (n - m)) < ⟨p₂.2.1 - i, by omega⟩ from
                Fin.lt_def.mpr (by dsimp; omega))
            exact Nat.lt_asymm hinv hmono
          · rw [hf2 p₂.1 (by omega) h2, hf3 p₂.2 (by omega)] at hinv
            have := (hrangeD ⟨p₂.1.1 - i, by omega⟩).2; omega
        · rw [hf3 p₂.1 (by omega), hf3 p₂.2 (by omega)] at hinv; omega
      have hp1_2 : i ≤ (p₁.2 : ℕ) := by
        by_contra hlt
        have h1 := (Finset.mem_filter.mp hp₁).2.1
        have hinv := (Finset.mem_filter.mp hp₁).2.2
        rw [hf1 p₁.1 hp1_1, hf1 p₁.2 (by omega)] at hinv; omega
      have hp2_2 : i ≤ (p₂.2 : ℕ) := by
        by_contra hlt
        have h1 := (Finset.mem_filter.mp hp₂).2.1
        have hinv := (Finset.mem_filter.mp hp₂).2.2
        rw [hf1 p₂.1 hp2_1, hf1 p₂.2 (by omega)] at hinv; omega
      exact Prod.ext (Fin.ext hfst) (Fin.ext (by omega))
    · rintro ⟨a, b⟩ _
      refine ⟨(⟨a.1, by omega⟩, ⟨i + b.1, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩
        rw [hf1 ⟨a.1, by omega⟩ a.2, hf2 ⟨i + b.1, by omega⟩ (Nat.le_add_right i b.1)
          (Nat.add_lt_add_left b.2 i)]
        dsimp only
        have := (hrangeD ⟨(i + b.1) - i, by omega⟩).2
        omega
      · exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem invCount_eigAlpha0_mul_eigSigmaD_col1 {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    {D : Finset (Fin (n + m))} (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) :
    invCount (fun j : Fin m ↦
        ((eigAlpha0 hm hi * eigSigmaD hm hi D hDsub hDcard hDge) (Fin.natAdd n j) : ℕ)) = 0 := by
  rw [invCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b⟩ _ ⟨hab, hinv⟩
  have hlt : a.1 < b.1 := hab
  change ((eigAlpha0 hm hi (eigSigmaD hm hi D hDsub hDcard hDge (Fin.natAdd n b))) : ℕ) <
    ((eigAlpha0 hm hi (eigSigmaD hm hi D hDsub hDcard hDge (Fin.natAdd n a))) : ℕ) at hinv
  have hrangeE := eigMidSdiff_orderEmbOfFin_range hm hi hDsub hDcard hDge
  by_cases ha : a.1 < i
  · rw [eigSigmaD_block4 hm hi hDsub hDcard hDge (x := Fin.natAdd n a) (by simp) (by simp; omega),
      eigAlpha0_col1_top hm hi (x := Fin.natAdd n a) (by simp) (by simp; omega)] at hinv
    by_cases hb : b.1 < i
    · rw [eigSigmaD_block4 hm hi hDsub hDcard hDge (x := Fin.natAdd n b) (by simp)
          (by simp; omega),
        eigAlpha0_col1_top hm hi (x := Fin.natAdd n b) (by simp) (by simp; omega)] at hinv
      simp at hinv; omega
    · rw [eigSigmaD_block5 hm hi hDsub hDcard hDge (x := Fin.natAdd n b) (by simp; omega)] at hinv
      have he := hrangeE ⟨(Fin.natAdd n b).1 - (n + i), by simp; omega⟩
      rw [eigAlpha0_mid hm hi he.1 he.2] at hinv
      simp only [Fin.val_natAdd] at he hinv
      simp at hinv; omega
  · rw [eigSigmaD_block5 hm hi hDsub hDcard hDge (x := Fin.natAdd n a) (by simp; omega),
      eigSigmaD_block5 hm hi hDsub hDcard hDge (x := Fin.natAdd n b) (by simp; omega)] at hinv
    have hea := hrangeE ⟨(Fin.natAdd n a).1 - (n + i), by simp; omega⟩
    have heb := hrangeE ⟨(Fin.natAdd n b).1 - (n + i), by simp; omega⟩
    rw [eigAlpha0_mid hm hi hea.1 hea.2, eigAlpha0_mid hm hi heb.1 heb.2] at hinv
    have hmono := ((eigMidFinset n m i \ D).orderEmbOfFin
      (card_sdiff_eigMidFinset hm hi hDsub hDcard hDge)).lt_iff_lt.mpr
      (show (⟨(Fin.natAdd n a).1 - (n + i), by simp; omega⟩ : Fin (m - i)) <
          ⟨(Fin.natAdd n b).1 - (n + i), by simp; omega⟩ from
        Fin.lt_def.mpr (by simp; omega))
    exact Nat.lt_asymm hinv hmono

private theorem sum_filter_lt_sdiff {n m i : ℕ} (_hm : m ≤ n) (hi : i ≤ m)
    {D : Finset (Fin (n + m))} (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) :
    (∑ d ∈ D, ((eigMidFinset n m i \ D).filter (· < d)).card) +
      i * (n - m) + Nat.choose (n - m) 2 = ∑ d ∈ D, (d : ℕ) := by
  let E := eigMidFinset n m i \ D
  let I0 : Finset (Fin (n + m)) := Finset.univ.filter fun x : Fin (n + m) ↦ (x : ℕ) < i
  have hI0card : I0.card = i := by
    have heq : I0 = Finset.univ.image fun a : Fin i ↦ (⟨a.1, by omega⟩ : Fin (n + m)) := by
      ext x
      simp only [I0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ by rw [← ha]; exact a.2⟩
    rw [heq, Finset.card_image_of_injective (f := fun a : Fin i ↦ (⟨a.1, by omega⟩ : Fin (n + m)))
      _ (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)),
      Finset.card_univ, Fintype.card_fin]
  have hpt : ∀ d ∈ D,
      (E.filter (· < d)).card + i + (D.filter (· < d)).card = (d : ℕ) := fun d hd ↦ by
    have hdi : i ≤ (d : ℕ) := hDge d hd
    have hdn : (d : ℕ) < n := mem_T0Finset.mp (hDsub hd)
    have hunion : Finset.univ.filter (· < d) = (E.filter (· < d) ∪ I0) ∪ D.filter (· < d) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, E,
        Finset.mem_sdiff, mem_eigMidFinset, I0]
      constructor
      · intro hxd
        have hxlt : (x : ℕ) < (d : ℕ) := hxd
        by_cases hxi : (x : ℕ) < i
        · exact Or.inl (Or.inr hxi)
        · by_cases hxD : x ∈ D
          · exact Or.inr ⟨hxD, hxd⟩
          · exact Or.inl (Or.inl ⟨⟨⟨by omega, by omega⟩, hxD⟩, hxd⟩)
      · rintro ((⟨_, hxd⟩ | hxi) | ⟨_, hxd⟩)
        · exact hxd
        · exact Fin.lt_def.mpr (by omega)
        · exact hxd
    have hd1 : Disjoint (E.filter (· < d)) I0 :=
      Finset.disjoint_left.mpr fun x hxE hxI ↦ by
        have h1 := mem_eigMidFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxE).1).1
        have h2 := (Finset.mem_filter.mp hxI).2
        omega
    have hd2 : Disjoint (E.filter (· < d) ∪ I0) (D.filter (· < d)) :=
      Finset.disjoint_left.mpr fun x hx1 hxD ↦ by
        have hmemD := (Finset.mem_filter.mp hxD).1
        rcases Finset.mem_union.mp hx1 with hxE | hxI
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxE).1).2 hmemD
        · have h1 := hDge x hmemD
          have h2 := (Finset.mem_filter.mp hxI).2
          omega
    rw [← card_fin_filter_lt d, hunion, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, hI0card]
  calc (∑ d ∈ D, (E.filter (· < d)).card) + i * (n - m) + Nat.choose (n - m) 2
      = (∑ d ∈ D, (E.filter (· < d)).card) + (∑ _d ∈ D, i) +
          ∑ d ∈ D, (D.filter (· < d)).card := by
        rw [Finset.sum_const, smul_eq_mul, hDcard, mul_comm, sum_filter_lt_eq_choose D, hDcard]
    _ = ∑ d ∈ D, ((E.filter (· < d)).card + i + (D.filter (· < d)).card) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ = ∑ d ∈ D, (d : ℕ) := Finset.sum_congr rfl hpt

private theorem card_invSet_eigSigmaD {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    {D : Finset (Fin (n + m))} (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m)
    (hDge : ∀ d ∈ D, i ≤ (d : ℕ)) :
    (invSet (eigSigmaD hm hi D hDsub hDcard hDge)).card =
      (∑ d ∈ D, ((eigMidFinset n m i \ D).filter (· < d)).card) +
        (m - i) * i + (m - i) * (m - i) + i * (m - i) := by
  set σ := eigSigmaD hm hi D hDsub hDcard hDge
  set E := eigMidFinset n m i \ D
  have hEcard : E.card = m - i := card_sdiff_eigMidFinset hm hi hDsub hDcard hDge
  have hσF := (mem_eigFt_iff σ).mp (eigSigmaD_mem_eigFt hm hi hDsub hDcard hDge)
  have hrangeD : ∀ k : Fin (n - m),
      i ≤ (D.orderEmbOfFin hDcard k : ℕ) ∧ (D.orderEmbOfFin hDcard k : ℕ) < n := fun k ↦
    mem_eigMidFinset.mp (subset_eigMidFinset hDsub hDge (Finset.orderEmbOfFin_mem D hDcard k))
  have hrangeE := eigMidSdiff_orderEmbOfFin_range hm hi hDsub hDcard hDge
  let S25 := (invSet σ).filter fun p ↦
    (i ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < i + (n - m)) ∧ n + i ≤ (p.2 : ℕ)
  let S34 := (invSet σ).filter fun p ↦
    (i + (n - m) ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < n) ∧ (n ≤ (p.2 : ℕ) ∧ (p.2 : ℕ) < n + i)
  let S35 := (invSet σ).filter fun p ↦
    (i + (n - m) ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < n) ∧ n + i ≤ (p.2 : ℕ)
  let S45 := (invSet σ).filter fun p ↦
    (n ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < n + i) ∧ n + i ≤ (p.2 : ℕ)
  have hunion : invSet σ = ((S25 ∪ S34) ∪ S35) ∪ S45 := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, S25, S34, S35, S45, Finset.mem_filter]
    constructor
    · intro hxy
      have hmem := hxy
      rw [invSet_def, Finset.mem_filter] at hxy
      obtain ⟨_, hlt, hinv⟩ := hxy
      have hlt' : (x : ℕ) < (y : ℕ) := hlt
      by_cases hx1 : (x : ℕ) < i
      · exfalso
        rw [eigSigmaD_block1 hm hi hDsub hDcard hDge hx1] at hinv
        by_cases hy1 : (y : ℕ) < n
        · exact Nat.lt_asymm (hσF.2.1 x y hlt hy1) (by
            rwa [eigSigmaD_block1 hm hi hDsub hDcard hDge hx1])
        · by_cases hy2 : (y : ℕ) < n + i
          · rw [eigSigmaD_block4 hm hi hDsub hDcard hDge (by omega) hy2] at hinv
            exact Nat.not_lt.mpr (show (x : ℕ) ≤ (y : ℕ) by omega) hinv
          · rw [eigSigmaD_block5 hm hi hDsub hDcard hDge (x := y) (Nat.le_of_not_lt hy2)] at hinv
            have := (hrangeE ⟨y.1 - (n + i), by omega⟩).1
            exact Nat.not_lt.mpr (show (x : ℕ) ≤ _ by omega) hinv
      · by_cases hx2 : (x : ℕ) < i + (n - m)
        · by_cases hy1 : (y : ℕ) < n
          · exact absurd (hσF.2.1 x y hlt hy1) (not_lt.mpr hinv.le)
          · by_cases hy2 : (y : ℕ) < n + i
            · exfalso
              rw [eigSigmaD_block2 hm hi hDsub hDcard hDge (by omega) hx2,
                eigSigmaD_block4 hm hi hDsub hDcard hDge (by omega) hy2] at hinv
              have := (hrangeD ⟨x.1 - i, by omega⟩).2
              exact Nat.not_lt.mpr (show _ ≤ (y : ℕ) by omega) hinv
            · exact Or.inl (Or.inl (Or.inl ⟨hmem, ⟨by omega, hx2⟩, by omega⟩))
        · by_cases hx3 : (x : ℕ) < n
          · by_cases hy1 : (y : ℕ) < n
            · exact absurd (hσF.2.1 x y hlt hy1) (not_lt.mpr hinv.le)
            · by_cases hy2 : (y : ℕ) < n + i
              · exact Or.inl (Or.inl (Or.inr ⟨hmem, ⟨by omega, hx3⟩, ⟨by omega, hy2⟩⟩))
              · exact Or.inl (Or.inr ⟨hmem, ⟨by omega, hx3⟩, by omega⟩)
          · by_cases hx4 : (x : ℕ) < n + i
            · by_cases hy2 : (y : ℕ) < n + i
              · exfalso
                rw [eigSigmaD_block4 hm hi hDsub hDcard hDge (by omega) hx4,
                  eigSigmaD_block4 hm hi hDsub hDcard hDge (by omega) hy2] at hinv
                exact Nat.lt_asymm hlt hinv
              · exact Or.inr ⟨hmem, ⟨by omega, hx4⟩, by omega⟩
            · exact absurd (hσF.2.2 x y (by omega) hlt) (not_lt.mpr hinv.le)
    · rintro (((h | h) | h) | h) <;> exact h.1
  have hdisj1 : Disjoint S25 S34 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj2 : Disjoint (S25 ∪ S34) S35 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have hp2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
  have hdisj3 : Disjoint ((S25 ∪ S34) ∪ S35) S45 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have hp2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
    · have := (Finset.mem_filter.mp h3).2; omega
  have hcard25 : S25.card = ∑ d ∈ D, (E.filter (· < d)).card := by
    have hbij : S25.card = ((D ×ˢ E).filter fun p : Fin (n + m) × Fin (n + m) ↦ p.2 < p.1).card :=
      Finset.card_bij (fun p _ ↦ (σ p.1, σ p.2))
        (fun p hp ↦ by
          simp only [S25, invSet_def, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨?_, ?_⟩, hp.1.2⟩
          · rw [eigSigmaD_block2 hm hi hDsub hDcard hDge hp.2.1.1 hp.2.1.2]
            exact Finset.orderEmbOfFin_mem D hDcard _
          · rw [eigSigmaD_block5 hm hi hDsub hDcard hDge hp.2.2]
            exact Finset.orderEmbOfFin_mem E hEcard _)
        (fun p₁ _ p₂ _ h ↦ Prod.ext (σ.injective (congrArg Prod.fst h))
          (σ.injective (congrArg Prod.snd h)))
        (fun ⟨d, e⟩ hde ↦ by
          simp only [Finset.mem_filter, Finset.mem_product] at hde
          let kd := (D.orderIsoOfFin hDcard).symm ⟨d, hde.1.1⟩
          let ke := (E.orderIsoOfFin hEcard).symm ⟨e, hde.1.2⟩
          have hd_eq : D.orderEmbOfFin hDcard kd = d := by
            simp [kd, ← Finset.coe_orderIsoOfFin_apply]
          have he_eq : E.orderEmbOfFin hEcard ke = e := by
            simp [ke, ← Finset.coe_orderIsoOfFin_apply]
          let x : Fin (n + m) := ⟨i + kd.1, by omega⟩
          let y : Fin (n + m) := ⟨n + i + ke.1, by omega⟩
          have hσx : σ x = d := by
            rw [eigSigmaD_block2 hm hi hDsub hDcard hDge (Nat.le_add_right i kd.1)
              (Nat.add_lt_add_left kd.2 i)]
            exact (congrArg (D.orderEmbOfFin hDcard) (Fin.ext (by dsimp [x]; omega))).trans hd_eq
          have hσy : σ y = e := by
            rw [eigSigmaD_block5 hm hi hDsub hDcard hDge (Nat.le_add_right (n + i) ke.1)]
            exact (congrArg (E.orderEmbOfFin hEcard) (Fin.ext (by dsimp [y]; omega))).trans he_eq
          refine ⟨(x, y), ?_, Prod.ext hσx hσy⟩
          simp only [S25, invSet_def, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨Fin.lt_def.mpr (by dsimp [x, y]; omega), by rw [hσx, hσy]; exact hde.2⟩,
            ⟨by dsimp [x]; omega, by dsimp [x]; omega⟩, by dsimp [y]; omega⟩)
    rw [hbij, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.card_filter]
  have hcard34 : S34.card = (m - i) * i := by
    have hbij : S34.card = (Finset.univ : Finset (Fin (m - i) × Fin i)).card :=
      Finset.card_bij
        (fun p hp ↦
          have h := (Finset.mem_filter.mp hp).2
          (⟨p.1.1 - (i + (n - m)), by omega⟩, ⟨p.2.1 - n, by omega⟩))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
          have hf := congrArg (fun q : Fin (m - i) × Fin i ↦ q.1.1) h
          have hs := congrArg (fun q : Fin (m - i) × Fin i ↦ q.2.1) h
          dsimp at hf hs
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        (fun ⟨a, b⟩ _ ↦ by
          have ha := a.2; have hb := b.2
          refine ⟨(⟨i + (n - m) + a.1, by omega⟩, ⟨n + b.1, by omega⟩), ?_,
            Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
          simp only [S34, invSet_def, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩,
            ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
          rw [eigSigmaD_block3 hm hi hDsub hDcard hDge (x := ⟨i + (n - m) + a.1, by omega⟩)
              (by dsimp; omega) (by dsimp; omega),
            eigSigmaD_block4 hm hi hDsub hDcard hDge (x := ⟨n + b.1, by omega⟩)
              (by dsimp; omega) (by dsimp; omega)]
          exact Fin.lt_def.mpr (by dsimp; omega))
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcard35 : S35.card = (m - i) * (m - i) := by
    have hbij : S35.card = (Finset.univ : Finset (Fin (m - i) × Fin (m - i))).card :=
      Finset.card_bij
        (fun p hp ↦
          have h := (Finset.mem_filter.mp hp).2
          (⟨p.1.1 - (i + (n - m)), by omega⟩, ⟨p.2.1 - (n + i), by omega⟩))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
          have hf := congrArg (fun q : Fin (m - i) × Fin (m - i) ↦ q.1.1) h
          have hs := congrArg (fun q : Fin (m - i) × Fin (m - i) ↦ q.2.1) h
          dsimp at hf hs
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        (fun ⟨a, b⟩ _ ↦ by
          have ha := a.2; have hb := b.2
          refine ⟨(⟨i + (n - m) + a.1, by omega⟩, ⟨n + i + b.1, by omega⟩), ?_,
            Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
          simp only [S35, invSet_def, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩,
            ⟨by omega, by omega⟩, by omega⟩
          rw [eigSigmaD_block3 hm hi hDsub hDcard hDge (x := ⟨i + (n - m) + a.1, by omega⟩)
              (by dsimp; omega) (by dsimp; omega),
            eigSigmaD_block5 hm hi hDsub hDcard hDge (x := ⟨n + i + b.1, by omega⟩)
              (by dsimp; omega)]
          have := (hrangeE ⟨(n + i + b.1) - (n + i), by omega⟩).2
          exact Fin.lt_def.mpr (by dsimp; omega))
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hcard45 : S45.card = i * (m - i) := by
    have hbij : S45.card = (Finset.univ : Finset (Fin i × Fin (m - i))).card :=
      Finset.card_bij
        (fun p hp ↦
          have h := (Finset.mem_filter.mp hp).2
          (⟨p.1.1 - n, by omega⟩, ⟨p.2.1 - (n + i), by omega⟩))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
          have hf := congrArg (fun q : Fin i × Fin (m - i) ↦ q.1.1) h
          have hs := congrArg (fun q : Fin i × Fin (m - i) ↦ q.2.1) h
          dsimp at hf hs
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        (fun ⟨a, b⟩ _ ↦ by
          have ha := a.2; have hb := b.2
          refine ⟨(⟨n + a.1, by omega⟩, ⟨n + i + b.1, by omega⟩), ?_,
            Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
          simp only [S45, invSet_def, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩,
            ⟨by omega, by omega⟩, by omega⟩
          rw [eigSigmaD_block4 hm hi hDsub hDcard hDge (x := ⟨n + a.1, by omega⟩)
              (by dsimp; omega) (by dsimp; omega),
            eigSigmaD_block5 hm hi hDsub hDcard hDge (x := ⟨n + i + b.1, by omega⟩)
              (by dsimp; omega)]
          have := (hrangeE ⟨(n + i + b.1) - (n + i), by omega⟩).2
          exact Fin.lt_def.mpr (by dsimp; omega))
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hunion, Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
    Finset.card_union_of_disjoint hdisj1, hcard25, hcard34, hcard35, hcard45]

private theorem neg_one_pow_eq_of_mod_two (k : Type*) [CommRing k] {a b : ℕ}
    (h : a % 2 = b % 2) : (-1 : k) ^ a = (-1 : k) ^ b := by
  have hmod : ∀ t : ℕ, (-1 : k) ^ t = (-1 : k) ^ (t % 2) := fun t ↦ by
    conv_lhs => rw [← Nat.div_add_mod t 2]
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hmod a, hmod b, h]

/-- For $D \subseteq T$ of cardinality $n - m$, the basis coordinate
$\langle r_t f_t v_T, v_{S(D)} \rangle$ equals
$(-1)^{\sum_{d \in D} d + \binom{n - m}{2} + (m - i)}$ if every element of $D$ is at least $i$,
and `0` otherwise. -/
theorem basisCoeff_eigRfvT_eigSubsetOfInter (k : Type*) [CommRing k] {n m i : ℕ}
    (hm : m ≤ n) (hi : i ≤ m) (D : Finset (Fin (n + m)))
    (hDsub : D ⊆ T0Finset n m) (hDcard : D.card = n - m) :
    basisCoeff k hm (eigRfvT k hm hi) (eigSubsetOfInter hm D hDsub hDcard) =
      if ∀ d ∈ D, i ≤ (d : ℕ) then
        (-1 : k) ^ ((∑ d ∈ D, (d : ℕ)) + Nat.choose (n - m) 2 + (m - i))
      else 0 := by
  classical
  rw [basisCoeff_eigRfvT_eq_sum]
  by_cases hDge : ∀ d ∈ D, i ≤ (d : ℕ)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hDge h)]
    set α₀ := eigAlpha0 hm hi
    set σ₀ := eigSigmaD hm hi D hDsub hDcard hDge
    rw [Finset.sum_eq_single_of_mem α₀ (eigAlpha0_mem_eigRt hm hi)]
    · rw [Finset.sum_eq_single_of_mem σ₀ (eigSigmaD_mem_eigFt hm hi hDsub hDcard hDge)]
      · have himg := image_eigAlpha0_mul_eigSigmaD hm hi hDsub hDcard hDge
        rw [coe_eigSubsetOfInter, ite_eq_left_iff.mpr (fun h ↦ absurd himg h)]
        rw [sign_perm_eq_neg_one_pow_invSet σ₀]
        have hcast : ((↑((-1 : ℤˣ) ^ (invSet σ₀).card : ℤˣ) : ℤ) : k) =
            (-1 : k) ^ (invSet σ₀).card := by simp
        rw [hcast, ← pow_add,
          invCount_eigAlpha0_mul_eigSigmaD_col0 hm hi hDsub hDcard hDge,
          invCount_eigAlpha0_mul_eigSigmaD_col1 hm hi hDsub hDcard hDge,
          card_invSet_eigSigmaD hm hi hDsub hDcard hDge]
        apply neg_one_pow_eq_of_mod_two k
        have hsum := sum_filter_lt_sdiff hm hi hDsub hDcard hDge
        have hsq : ((m - i) * (m - i)) % 2 = (m - i) % 2 := by
          rw [Nat.mul_mod]
          rcases Nat.mod_two_eq_zero_or_one (m - i) with h | h <;> simp [h]
        have hcomm : (m - i) * i = i * (m - i) := Nat.mul_comm (m - i) i
        omega
      · intro σ hσ hne
        rw [coe_eigSubsetOfInter, ite_eq_right_iff]
        intro himg
        exact absurd (eq_eigSigmaD_of_image_eq hm hi hDsub hDcard hDge hσ himg) hne
    · intro α hα hne
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      rw [coe_eigSubsetOfInter, ite_eq_right_iff]
      intro himg
      exact absurd (eq_eigAlpha0_and_ge_of_image_eq hm hi hα hσ himg).1 hne
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hDge)]
    refine Finset.sum_eq_zero fun α hα ↦ Finset.sum_eq_zero fun σ hσ ↦ ?_
    rw [coe_eigSubsetOfInter, ite_eq_right_iff]
    intro himg
    exact absurd (eq_eigAlpha0_and_ge_of_image_eq hm hi hα hσ himg).2 hDge

/-! ## Evaluation of $\langle \varphi(r_t f_t v_T), v_T \rangle$ -/

/-- For all $i \le m \le n$, the $v_T$-coordinate of $\varphi(r_t f_t v_T)$ equals
`garnirEigenvalue n m i`. -/
theorem basisCoeff_garnirMap_eigRfvT_T0 (k : Type*) [CommRing k] {n m i : ℕ}
    (hm : m ≤ n) (hi : i ≤ m) :
    basisCoeff k hm (garnirMap k hm (eigRfvT k hm hi)) (T0Sub n m) =
      (garnirEigenvalue n m i : k) := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have hi0 : i = 0 := by omega
    subst hi0
    have hmem : garnirMap k hm (eigRfvT k hm le_rfl) ∈
        SymmetricGroup.garnirMaxSubmodule k (twoColumnDiagram n 0) := by
      rw [← garnirSubspace_eq_garnirMaxSubmodule k hm, ← garnirSubrep_toSubmodule k hm,
        ← range_garnirMap k hm]
      exact ⟨eigRfvT k hm le_rfl, rfl⟩
    have hbot : SymmetricGroup.garnirMaxSubmodule k (twoColumnDiagram n 0) = ⊥ := by
      rw [SymmetricGroup.garnirMaxSubmodule_def, iSup_eq_bot]
      intro c
      cases c with
      | zero =>
        exact SymmetricGroup.garnirMaxColSubmodule_eq_bot_of_colLen_eq_zero k
          (twoColumnDiagram n 0) 0 (colLen_twoColumnDiagram_one hm)
      | succ c =>
        exact SymmetricGroup.garnirMaxColSubmodule_eq_bot_of_colLen_eq_zero k
          (twoColumnDiagram n 0) (c + 1) (colLen_twoColumnDiagram_add_two n 0 c)
    rw [hbot, Submodule.mem_bot] at hmem
    rw [hmem, basisCoeff_def, map_zero, Finsupp.zero_apply, garnirEigenvalue_at_max, Int.cast_zero]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    set v := eigRfvT k hm hi
    have hv_exp : v = ∑ S : {S : Finset (Fin (n + m)) // S.card = n},
        basisCoeff k hm v S • vBasis k hm S := by
      simp_rw [basisCoeff_def]
      exact ((vBasis k hm).sum_repr v).symm
    have hmap : garnirMap k hm v = ∑ S : {S : Finset (Fin (n + m)) // S.card = n},
        basisCoeff k hm v S • garnirVec k hm S := by
      conv_lhs => rw [hv_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [map_smul, garnirMap_apply_vBasis]
    have hcoeff : basisCoeff k hm (garnirMap k hm v) (T0Sub n m) =
        ∑ S : {S : Finset (Fin (n + m)) // S.card = n},
          basisCoeff k hm v S * basisCoeff k hm (garnirVec k hm S) (T0Sub n m) := by
      rw [basisCoeff_def, hmap, map_sum,
        show (∑ S : {S : Finset (Fin (n + m)) // S.card = n},
            (vBasis k hm).repr (basisCoeff k hm v S • garnirVec k hm S)) (T0Sub n m) =
          ∑ S : {S : Finset (Fin (n + m)) // S.card = n},
            (vBasis k hm).repr (basisCoeff k hm v S • garnirVec k hm S) (T0Sub n m) from
          map_sum (Finsupp.applyAddHom (T0Sub n m)) _ _]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← basisCoeff_def]
    rw [hcoeff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (T0Sub n m))]
    have hT0 : basisCoeff k hm v (T0Sub n m) *
        basisCoeff k hm (garnirVec k hm (T0Sub n m)) (T0Sub n m) = 1 := by
      rw [basisCoeff_eigRfvT_T0 k hm hi, basisCoeff_garnirVec k hm1 hm (T0Sub n m) (T0Sub n m)]
      simp
    rw [hT0]
    have hrest :
        ∑ S ∈ Finset.univ.erase (T0Sub n m),
          basisCoeff k hm v S * basisCoeff k hm (garnirVec k hm S) (T0Sub n m) =
        ∑ D ∈ (T0Finset n m).powersetCard (n - m),
          (if ∀ d ∈ D, i ≤ (d : ℕ) then
            (-1 : k) ^ ((∑ d ∈ D, (d : ℕ)) + Nat.choose (n - m) 2 + (m - i))
          else 0) *
            (-1 : k) ^ ((∑ d ∈ D, (d : ℕ)) + Nat.choose (n - m) 2 + 1) := by
      have hfilter :
          ∑ S ∈ Finset.univ.erase (T0Sub n m),
            basisCoeff k hm v S * basisCoeff k hm (garnirVec k hm S) (T0Sub n m) =
          ∑ S ∈ Finset.univ.filter (fun S : {S : Finset (Fin (n + m)) // S.card = n} ↦
              (S.1 ∩ T0Finset n m).card = n - m),
            basisCoeff k hm v S *
              (-1 : k) ^ ((∑ d ∈ S.1 ∩ T0Finset n m, (d : ℕ)) + Nat.choose (n - m) 2 + 1) := by
        rw [Finset.sum_filter]
        have hT0_zero :
            (if ((T0Sub n m).1 ∩ T0Finset n m).card = n - m then
              basisCoeff k hm v (T0Sub n m) *
                (-1 : k) ^ ((∑ d ∈ (T0Sub n m).1 ∩ T0Finset n m, (d : ℕ)) +
                  Nat.choose (n - m) 2 + 1)
            else 0) = 0 := by
          rw [ite_eq_right_iff]
          intro hcard
          rw [coe_T0Sub, Finset.inter_self, card_T0Finset] at hcard
          omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (T0Sub n m)), hT0_zero, zero_add]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hne : S ≠ T0Sub n m := (Finset.mem_erase.mp hS).1
        rw [basisCoeff_garnirVec k hm1 hm S (T0Sub n m),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), coe_T0Sub]
        split_ifs <;> simp
      rw [hfilter]
      refine Finset.sum_bij (fun S _ ↦ S.1 ∩ T0Finset n m) ?_ ?_ ?_ ?_
      · intro S hS
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.inter_subset_right, (Finset.mem_filter.mp hS).2⟩
      · intro S₁ hS₁ S₂ hS₂ h
        have hc1 := (Finset.mem_filter.mp hS₁).2
        have hc2 := (Finset.mem_filter.mp hS₂).2
        rw [eq_eigSubsetOfInter_of_card_inter hm S₁ hc1,
          eq_eigSubsetOfInter_of_card_inter hm S₂ hc2]
        apply Subtype.ext
        rw [coe_eigSubsetOfInter, coe_eigSubsetOfInter, h]
      · intro D hD
        obtain ⟨hDsub, hDcard⟩ := Finset.mem_powersetCard.mp hD
        refine ⟨eigSubsetOfInter hm D hDsub hDcard, ?_,
          eigSubsetOfInter_inter_T0 hm D hDsub hDcard⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [eigSubsetOfInter_inter_T0, hDcard]⟩
      · intro S hS
        have hc := (Finset.mem_filter.mp hS).2
        congr 1
        rw [eq_eigSubsetOfInter_of_card_inter hm S hc,
          basisCoeff_eigRfvT_eigSubsetOfInter k hm hi _ Finset.inter_subset_right hc,
          eigSubsetOfInter_inter_T0]
    rw [hrest]
    have hsimp_sum :
        ∑ D ∈ (T0Finset n m).powersetCard (n - m),
          (if ∀ d ∈ D, i ≤ (d : ℕ) then
            (-1 : k) ^ ((∑ d ∈ D, (d : ℕ)) + Nat.choose (n - m) 2 + (m - i))
          else 0) *
            (-1 : k) ^ ((∑ d ∈ D, (d : ℕ)) + Nat.choose (n - m) 2 + 1) =
        ∑ _D ∈ (eigMidFinset n m i).powersetCard (n - m), -((-1 : k) ^ (m - i)) := by
      have hterm : ∀ D ∈ (T0Finset n m).powersetCard (n - m),
          (if ∀ d ∈ D, i ≤ (d : ℕ) then
            (-1 : k) ^ ((∑ d ∈ D, (d : ℕ)) + Nat.choose (n - m) 2 + (m - i))
          else 0) *
            (-1 : k) ^ ((∑ d ∈ D, (d : ℕ)) + Nat.choose (n - m) 2 + 1) =
          if ∀ d ∈ D, i ≤ (d : ℕ) then -((-1 : k) ^ (m - i)) else 0 := fun D _ ↦ by
        split_ifs with h
        · rw [← pow_add]
          set M := (∑ d ∈ D, (d : ℕ)) + Nat.choose (n - m) 2
          have hexp : M + (m - i) + (M + 1) = 2 * M + (m - i) + 1 := by ring
          rw [hexp, pow_succ, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, mul_neg_one]
        · exact zero_mul _
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      congr 1
      ext D
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hDsub, hDcard⟩, hDge⟩
        exact ⟨subset_eigMidFinset hDsub hDge, hDcard⟩
      · rintro ⟨hDsub, hDcard⟩
        exact ⟨⟨fun d hd ↦ mem_T0Finset.mpr (mem_eigMidFinset.mp (hDsub hd)).2, hDcard⟩,
          fun d hd ↦ (mem_eigMidFinset.mp (hDsub hd)).1⟩
    rw [hsimp_sum, Finset.sum_const, Finset.card_powersetCard, card_eigMidFinset hm hi,
      ← Nat.choose_symm (by omega : n - m ≤ n - i),
      show n - i - (n - m) = m - i by omega, nsmul_eq_mul, mul_neg, ← sub_eq_add_neg,
      garnirEigenvalue_def]
    push_cast
    rfl

/-! ## Multiplicity-one uniqueness and Theorem `eigens` -/

/-- Multiplicity-one uniqueness inside $V_{n,m}$: over any characteristic-zero field `k`, any two
irreducible subrepresentations of $V_{n,m}$ isomorphic to $S^{2^i 1^{n+m-2i}}_k$ coincide. -/
theorem eq_of_isIrreducible_of_iso_specht (k : Type*) [Field k] [CharZero k] {n m i : ℕ}
    (hm : m ≤ n) (hi : i ≤ m)
    {W₁ W₂ : Subrepresentation (twoColumnTabloidRep k n m)}
    (h1 : Representation.IsIrreducible W₁.toRepresentation)
    (h2 : Representation.IsIrreducible W₂.toRepresentation)
    (hiso1 : Nonempty (FDRep.of (W₁.toRepresentation.comp
        (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom) ≅
      TauCeti.spechtModule (R := k) (twoColumnIdxPartition hm hi)))
    (hiso2 : Nonempty (FDRep.of (W₂.toRepresentation.comp
        (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom) ≅
      TauCeti.spechtModule (R := k) (twoColumnIdxPartition hm hi))) :
    W₁ = W₂ := by
  let V_FD : FDRep k (Equiv.Perm (Fin (n + m))) :=
    FDRep.of ((twoColumnTabloidRep k n m).comp
      (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom)
  have hV_eq : twoColumnFDRep k hm = V_FD := twoColumnFDRep_def k hm
  let W₁_FD : FDRep k (Equiv.Perm (Fin (n + m))) :=
    FDRep.of (W₁.toRepresentation.comp (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom)
  let W₂_FD : FDRep k (Equiv.Perm (Fin (n + m))) :=
    FDRep.of (W₂.toRepresentation.comp (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom)
  obtain ⟨iso1⟩ := hiso1
  obtain ⟨iso2⟩ := hiso2
  let iso12 : W₁_FD ≅ W₂_FD := iso1 ≪≫ iso2.symm
  let ι₁ : W₁_FD ⟶ V_FD :=
    (FDRep.forget₂HomLinearEquiv W₁_FD V_FD)
      (Rep.ofHom ⟨W₁.toSubmodule.subtype, fun _ ↦ by ext x; rfl⟩)
  let ι₂ : W₂_FD ⟶ V_FD :=
    (FDRep.forget₂HomLinearEquiv W₂_FD V_FD)
      (Rep.ofHom ⟨W₂.toSubmodule.subtype, fun _ ↦ by ext x; rfl⟩)
  have hι₁_apply : ∀ x : W₁.toSubmodule,
      ι₁.hom.hom.hom x = (x : twoColumnTabloidSpace k n m) := fun x ↦
    FDRep.forget₂HomLinearEquiv_apply W₁_FD V_FD _ x
  have hι₂_apply : ∀ x : W₂.toSubmodule,
      ι₂.hom.hom.hom x = (x : twoColumnTabloidSpace k n m) := fun x ↦
    FDRep.forget₂HomLinearEquiv_apply W₂_FD V_FD _ x
  have hι₁_ne : ι₁ ≠ 0 := by
    intro h0
    have : Nontrivial W₁.toSubmodule := h1.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : W₁.toSubmodule)
    have h := congrArg (fun f : W₁_FD ⟶ V_FD ↦ f.hom.hom.hom x) h0
    rw [hι₁_apply] at h
    exact hx (Subtype.ext h)
  have hι₂_ne : ι₂ ≠ 0 := by
    intro h0
    have : Nontrivial W₂.toSubmodule := h2.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : W₂.toSubmodule)
    have h := congrArg (fun f : W₂_FD ⟶ V_FD ↦ f.hom.hom.hom x) h0
    rw [hι₂_apply] at h
    exact hx (Subtype.ext h)
  have hfin1 : Module.finrank k (W₁_FD ⟶ V_FD) = 1 := by
    rw [← hV_eq, (Linear.homCongr k iso1 (Iso.refl (twoColumnFDRep k hm))).finrank_eq]
    exact (finrank_hom_spechtModule_twoColumnFDRep k hm (twoColumnIdxPartition hm hi)).trans
      (ite_eq_left_iff.mpr (fun h ↦ absurd ⟨i, hi, rfl⟩ h))
  let ψ : W₁_FD ⟶ V_FD := iso12.hom ≫ ι₂
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ι₁ hι₁_ne).mp hfin1 ψ
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hc
    have h0 : ι₂ = 0 := by
      have := congrArg (fun f : W₁_FD ⟶ V_FD ↦ iso12.inv ≫ f) hc
      simpa [ψ] using this.symm
    exact hι₂_ne h0
  apply Subrepresentation.toSubmodule_injective
  ext v
  constructor
  · intro hv
    have hcv := congrArg (fun f : W₁_FD ⟶ V_FD ↦ f.hom.hom.hom ⟨v, hv⟩) hc
    have hL : (c • ι₁).hom.hom.hom ⟨v, hv⟩ = c • v := by
      change c • (ι₁.hom.hom.hom ⟨v, hv⟩) = c • v
      rw [hι₁_apply]
    have hR : ψ.hom.hom.hom ⟨v, hv⟩ =
        (iso12.hom.hom.hom.hom ⟨v, hv⟩ : twoColumnTabloidSpace k n m) := by
      change ι₂.hom.hom.hom (iso12.hom.hom.hom.hom ⟨v, hv⟩) = _
      exact hι₂_apply _
    rw [hL, hR] at hcv
    have hmem : c • v ∈ W₂.toSubmodule := hcv ▸ (iso12.hom.hom.hom.hom ⟨v, hv⟩).2
    have hmem' := W₂.toSubmodule.smul_mem c⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hmem'
  · intro hv
    let x : W₁.toSubmodule := iso12.inv.hom.hom.hom ⟨v, hv⟩
    have hinv : iso12.hom.hom.hom.hom x = ⟨v, hv⟩ := by
      change (iso12.inv ≫ iso12.hom).hom.hom.hom ⟨v, hv⟩ = ⟨v, hv⟩
      rw [iso12.inv_hom_id]
      rfl
    have hcx := congrArg (fun f : W₁_FD ⟶ V_FD ↦ f.hom.hom.hom x) hc
    have hL : (c • ι₁).hom.hom.hom x = c • (x : twoColumnTabloidSpace k n m) := by
      change c • (ι₁.hom.hom.hom x) = _
      rw [hι₁_apply]
    have hR : ψ.hom.hom.hom x = v := by
      change ι₂.hom.hom.hom (iso12.hom.hom.hom.hom x) = v
      rw [hinv, hι₂_apply]
    rw [hL, hR] at hcx
    exact hcx ▸ W₁.toSubmodule.smul_mem c x.2

/-- Over any characteristic-zero field `k`, for all $i \le m \le n$, the Garnir operator
$\varphi : V_{n,m} \to V_{n,m}$ acts on the irreducible subrepresentation $W \le V_{n,m}$
isomorphic to $S^{2^i 1^{n+m-2i}}_k$ as scalar multiplication by
$w_i = 1 - \binom{n - i}{m - i} (-1)^{m - i}$. -/
theorem garnirMap_eq_eigenvalue_smul (k : Type*) [Field k] [CharZero k] {n m i : ℕ}
    (hm : m ≤ n) (hi : i ≤ m)
    (W : Subrepresentation (twoColumnTabloidRep k n m))
    (hW : Representation.IsIrreducible W.toRepresentation)
    (hiso : Nonempty (FDRep.of (W.toRepresentation.comp
        (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom) ≅
      TauCeti.spechtModule (R := k) (twoColumnIdxPartition hm hi)))
    (w : twoColumnTabloidSpace k n m) (hw : w ∈ W.toSubmodule) :
    garnirMap k hm w = (garnirEigenvalue n m i : k) • w := by
  obtain ⟨W₀, hW₀_irr, hW₀_iso, hmem₀⟩ := eigRfvT_mem_spechtSubrep k hm hi
  have hWeq : W = W₀ := eq_of_isIrreducible_of_iso_specht k hm hi hW hW₀_irr hiso hW₀_iso
  subst hWeq
  have : Representation.IsIrreducible W.toRepresentation := hW
  obtain ⟨c, hc⟩ := garnirMap_smul_of_isIrreducible k hm W
  have hval := congrArg (fun v ↦ basisCoeff k hm v (T0Sub n m)) (hc (eigRfvT k hm hi) hmem₀)
  rw [basisCoeff_garnirMap_eigRfvT_T0 k hm hi, basisCoeff_def, map_smul, Finsupp.smul_apply,
    smul_eq_mul, ← basisCoeff_def, basisCoeff_eigRfvT_T0 k hm hi, mul_one] at hval
  rw [hc w hw, hval]

end Papers.arxiv_2307_00587
