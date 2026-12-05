module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429, https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04429.IntegralReduction
public import Papers.arxiv_2302_04429.ExplicitFormulas

/-!
# Iwahori Congruence Invariance and General-Level Partition Bijection

This module formalizes Lemma 3.2 (Iwahori congruence invariance of
$\omega(\det X)|\det X|_F^{-s}$) and the level-partition bijection reindexing the general-$t$
($0 < t \le n$) contributing orbit indices $(\sigma, h, \varepsilon)$ into partition keys
$(\sigma, L, k, \nu)$, nonnegative tail increments $m$, and fixed-point signs $b$ for Masahiro
Watanabe, *On the calculation of the ramified Siegel series* (`arXiv:2302.04429`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04429.symCongr_iwahori_mem_nondegSymSet`,
  `Papers.arxiv_2302_04429.omega_det_mul_abs_symCongr_iwahori`: Lemma 3.2 invariance of
  nondegeneracy and $\omega(\det X)|\det X|_F^{-s}$ under $\Gamma_0$-congruence.
- `Papers.arxiv_2302_04429.lamToH`, `Papers.arxiv_2302_04429.stepOfNuM`,
  `Papers.arxiv_2302_04429.lamOfNuM`, `Papers.arxiv_2302_04429.ContribKey`,
  `Papers.arxiv_2302_04429.epsOfBool`, `Papers.arxiv_2302_04429.contribOrbitEquiv`:
  level-partition bijection and invariant bridges for $0 < t \le n$.

## Source correspondence

- `main.tex` lines 681–683 (Lemma 3.2) and lines 1171–1396
  (Section 5 level-partition bijection and orbit invariants).
-/

public section

namespace Papers.arxiv_2302_04429

open Filter IsLocalRing IsNonarchimedeanLocalField Matrix MeasureTheory TauCeti
open scoped ValuativeRel

/-! ### Section 1: Lemma 3.2 (Iwahori Congruence Invariance) -/

section Lemma32

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Left congruence by an element of the Iwahori subgroup $\Gamma_0$ preserves `nondegSymSet`. -/
theorem symCongr_iwahori_mem_nondegSymSet {n : ℕ} (γ : iwahoriSubgroup F n)
    {X : symSubmodule F n} (hX : X ∈ nondegSymSet F n) :
    symCongr (γ.1.val.map (algebraMap 𝒪[F] F)) X ∈ nondegSymSet F n :=
  iwahoriOrbitSet_subset_nondegSymSet hX
    (mem_iwahoriOrbitSet_iff_exists_iwahoriSubgroup.mpr ⟨γ.1, γ.2, rfl⟩)

/-- **Lemma 3.2:** For $\gamma \in \Gamma_0$ and a nondegenerate symmetric matrix $X$, the term
$\omega(\det X)\,|\det X|_F^{-s}$ is invariant under $X \mapsto \gamma X \gamma^{\mathrm{T}}$
whenever $\omega^2 = 1$. -/
theorem omega_det_mul_abs_symCongr_iwahori {n : ℕ} (γ : iwahoriSubgroup F n)
    {X : symSubmodule F n} (hX : X ∈ nondegSymSet F n) (ω : Fˣ →* ℂˣ)
    (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (s : ℂ) :
    let Y := symCongr (γ.1.val.map (algebraMap 𝒪[F] F)) X
    Y ∈ nondegSymSet F n ∧
      ∀ (hY : (Y : Matrix (Fin n) (Fin n) F).det ≠ 0)
        (hX' : (X : Matrix (Fin n) (Fin n) F).det ≠ 0),
        (ω (Units.mk0 (Y : Matrix (Fin n) (Fin n) F).det hY) : ℂ) *
            ((normalizedAbsoluteValue F
              (Y : Matrix (Fin n) (Fin n) F).det : ℝ) : ℂ) ^ (-s) =
          (ω (Units.mk0 (X : Matrix (Fin n) (Fin n) F).det hX') : ℂ) *
            ((normalizedAbsoluteValue F
              (X : Matrix (Fin n) (Fin n) F).det : ℝ) : ℂ) ^ (-s) := by
  intro Y; refine ⟨symCongr_iwahori_mem_nondegSymSet γ hX, fun hY hX' ↦ ?_⟩
  let dγ : 𝒪[F]ˣ := Matrix.GeneralLinearGroup.det γ.1
  let uγ : Fˣ := Units.map (Subring.subtype 𝒪[F]).toMonoidHom dγ
  have hu_coe : (uγ : F) = (γ.1.val.map (algebraMap 𝒪[F] F)).det := by
    change algebraMap 𝒪[F] F γ.1.val.det = _; rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hdet_eq : (Y : Matrix (Fin n) (Fin n) F).det =
      (uγ : F) ^ 2 * (X : Matrix (Fin n) (Fin n) F).det := by
    change (symCongr (γ.1.val.map (algebraMap 𝒪[F] F)) X : Matrix (Fin n) (Fin n) F).det = _
    rw [coe_symCongr, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← hu_coe]; ring
  have hunit_eq : Units.mk0 (Y : Matrix (Fin n) (Fin n) F).det hY =
      uγ ^ 2 * Units.mk0 (X : Matrix (Fin n) (Fin n) F).det hX' := by
    ext; simpa [Units.val_mul, Units.val_pow_eq_pow_val] using hdet_eq
  have habs_eq : normalizedAbsoluteValue F (Y : Matrix (Fin n) (Fin n) F).det =
      normalizedAbsoluteValue F (X : Matrix (Fin n) (Fin n) F).det := by
    rw [hdet_eq, map_mul, map_pow, show (uγ : F) = ((dγ : 𝒪[F]) : F) from rfl,
      TauCeti.normalizedAbsoluteValue_coe_unit dγ, one_pow, one_mul]
  rw [hunit_eq, map_mul, Units.val_mul, map_pow, hω uγ, Units.val_one, one_mul, habs_eq]

end Lemma32

/-! ### Section 2: Level-Partition Bijection and Invariant Bridges -/

section LevelBijection

private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] (L : List (Finset α)) (i : α) :
    i ∈ L.foldr (· ∪ ·) (∅ : Finset α) ↔ ∃ S ∈ L, i ∈ S := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]

private lemma mem_foldr_union_iff_exists_getElem {n : ℕ} (L : List (Finset (Fin n)))
    (i : Fin n) : i ∈ L.foldr (· ∪ ·) (∅ : Finset (Fin n)) ↔ ∃ l : Fin L.length, i ∈ L[l] :=
  (mem_foldr_union_iff L i).trans
    ⟨fun ⟨_, hS, hi⟩ ↦ let ⟨l, hl, h⟩ := List.mem_iff_getElem.mp hS; ⟨⟨l, hl⟩, h ▸ hi⟩,
     fun ⟨l, hi⟩ ↦ ⟨L[l], List.getElem_mem l.isLt, hi⟩⟩

private lemma card_foldr_union_eq_sum_local {n : ℕ} {L : List (Finset (Fin n))}
    (hdisj : L.Pairwise Disjoint) :
    (L.foldr (· ∪ ·) (∅ : Finset (Fin n))).card = (L.map Finset.card).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hpw := List.pairwise_cons.mp hdisj
    rw [List.foldr_cons, List.map_cons, List.sum_cons, Finset.card_union_of_disjoint
      (Finset.disjoint_right.mpr fun x hx ↦
        let ⟨S, hS, hxS⟩ := (mem_foldr_union_iff t x).mp hx
        Finset.disjoint_right.mp (hpw.1 S hS) hxS), ih hpw.2]

/-- Every index `i : Fin n` belongs to a unique block `L[l]` of a $\sigma$-partition. -/
theorem exists_unique_block_of_isSigmaPartition {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) (i : Fin n) :
    ∃! l : Fin L.length, i ∈ L[l] := by
  rcases (isSigmaPartition_def σ L).mp hL with ⟨_, hdisj, _, huniv⟩
  obtain ⟨l₀, hl₀⟩ := (mem_foldr_union_iff_exists_getElem L i).mp (huniv ▸ Finset.mem_univ i)
  refine ⟨l₀, hl₀, fun l hl ↦ by_contra fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact Finset.disjoint_left.mp
      (List.pairwise_iff_getElem.mp hdisj _ _ l.isLt l₀.isLt hlt) hl hl₀
  · exact Finset.disjoint_left.mp
      (List.pairwise_iff_getElem.mp hdisj _ _ l₀.isLt l.isLt hlt) hl₀ hl

/-- Blocks of a $\sigma$-partition are pairwise disjoint over any index subset. -/
theorem pairwiseDisjoint_blocks {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) (S : Finset (Fin L.length)) :
    Set.PairwiseDisjoint (↑S) (fun l : Fin L.length ↦ L[l]) := fun a _ b _ hab ↦ by
  have hpw := ((isSigmaPartition_def σ L).mp hL).2.1
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
  · exact List.pairwise_iff_getElem.mp hpw a.val b.val a.isLt b.isLt hlt
  · exact (List.pairwise_iff_getElem.mp hpw b.val a.val b.isLt a.isLt hlt).symm

/-- Predicate-filtered blocks of a $\sigma$-partition are pairwise disjoint. -/
theorem pairwiseDisjoint_blocks_filter {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) (S : Finset (Fin L.length))
    (P : Fin n → Prop) [DecidablePred P] :
    Set.PairwiseDisjoint (↑S) (fun l : Fin L.length ↦ L[l].filter P) :=
  fun _ ha _ hb hab ↦ Finset.disjoint_filter_filter (pairwiseDisjoint_blocks hL S ha hb hab)

/-- Partitioning the fixed points of $\sigma$ across the blocks of a $\sigma$-partition. -/
theorem biUnion_blocks_filter_fixed {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) :
    (Finset.univ.filter fun i : Fin n ↦ σ i = i) =
      (Finset.univ : Finset (Fin L.length)).biUnion (fun l ↦ L[l].filter fun i ↦ σ i = i) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  obtain ⟨l, hl, _⟩ := exists_unique_block_of_isSigmaPartition hL i
  exact ⟨fun hi ↦ ⟨l, hl, hi⟩, fun ⟨_, _, hi⟩ ↦ hi⟩

private lemma fin_sum_cast {α : Type*} [AddCommMonoid α] {m r : ℕ} (h : m = r) (f : Fin r → α) :
    (∑ a : Fin m, f ⟨a.val, h ▸ a.isLt⟩) = ∑ l : Fin r, f l := by subst h; rfl

@[to_additive]
private lemma fin_prod_filter_lt {α : Type*} [CommMonoid α] {r k : ℕ} (hk : k ≤ r)
    (f : Fin r → α) :
    (∏ l ∈ Finset.univ.filter (fun l : Fin r ↦ l.val < k), f l) =
      ∏ j : Fin k, f ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ :=
  Finset.prod_bij (fun l hl ↦ ⟨l.val, (Finset.mem_filter.mp hl).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩) fun _ _ ↦ rfl

private lemma fin_filter_le_zero {r : ℕ} (h0 : 0 < r) :
    Finset.univ.filter (· ≤ (⟨0, h0⟩ : Fin r)) = {⟨0, h0⟩} := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Fin.le_def, Fin.ext_iff]; omega

private lemma sum_filter_le_cast {α : Type*} [AddCommMonoid α] {r m : ℕ} (hm : m ≤ r)
    (a : ℕ) (ha : a < m) (f : Fin r → α) :
    (∑ j ∈ Finset.univ.filter (· ≤ (⟨a, lt_of_lt_of_le ha hm⟩ : Fin r)), f j) =
      ∑ j ∈ Finset.univ.filter (· ≤ (⟨a, ha⟩ : Fin m)),
        f ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ :=
  Finset.sum_bij
    (fun j hj ↦ ⟨j.val, lt_of_le_of_lt (Fin.le_def.mp (Finset.mem_filter.mp hj).2) ha⟩)
    (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
    fun _ _ ↦ rfl

/-- Exponent tuple $h : \mathrm{Fin}\, n \to \mathbb{Z}$ assigning constant value `lam l` to
every index $i \in L_l$. -/
def lamToH {n : ℕ} (L : List (Finset (Fin n))) (lam : Fin L.length → ℤ) (i : Fin n) : ℤ :=
  ∑ l : Fin L.length, if i ∈ L[l] then lam l else 0

/-- Defining formula for `lamToH`. -/
theorem lamToH_def {n : ℕ} (L : List (Finset (Fin n))) (lam : Fin L.length → ℤ) (i : Fin n) :
    lamToH L lam i = ∑ l : Fin L.length, if i ∈ L[l] then lam l else 0 := by rfl

/-- Evaluation of `lamToH L lam i` on a block `L[l₀]` of a $\sigma$-partition. -/
theorem lamToH_apply_of_mem {n : ℕ} {σ : Equiv.Perm (Fin n)} {L : List (Finset (Fin n))}
    (hL : IsSigmaPartition σ L) (lam : Fin L.length → ℤ) {l₀ : Fin L.length} {i : Fin n}
    (hi : i ∈ L[l₀]) : lamToH L lam i = lam l₀ := by
  rw [lamToH, Finset.sum_eq_single l₀]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd hi h
  · intro _ _ hne; exact ite_eq_right_iff.mpr fun hl ↦
      absurd ((exists_unique_block_of_isSigmaPartition hL i).unique hl hi) hne
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Invariance of `lamToH L lam` under $\sigma$ for a $\sigma$-partition `L`. -/
theorem lamToH_perm_invariant {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) (lam : Fin L.length → ℤ) (i : Fin n) :
    lamToH L lam (σ i) = lamToH L lam i := by
  obtain ⟨l₀, hl₀, _⟩ := exists_unique_block_of_isSigmaPartition hL i
  rw [lamToH_apply_of_mem hL lam
    (((isSigmaPartition_def σ L).mp hL).2.2.1 L[l₀] (List.getElem_mem l₀.isLt) i hl₀),
    lamToH_apply_of_mem hL lam hl₀]

private lemma image_lamToH_eq {n : ℕ} {σ : Equiv.Perm (Fin n)} {L : List (Finset (Fin n))}
    (hL : IsSigmaPartition σ L) (lam : Fin L.length → ℤ) :
    Finset.univ.image (lamToH L lam) = Finset.univ.image lam := by
  ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ let ⟨l, hl, _⟩ := exists_unique_block_of_isSigmaPartition hL i
      ⟨l, (lamToH_apply_of_mem hL lam hl).symm.trans hi⟩,
    fun ⟨l, hl⟩ ↦ let ⟨i, hi⟩ :=
        ((isSigmaPartition_def σ L).mp hL).1 L[l] (List.getElem_mem l.isLt)
      ⟨i, (lamToH_apply_of_mem hL lam hi).trans hl⟩⟩

private lemma image_iwahoriSortedValues {n : ℕ} (h : Fin n → ℤ) :
    Finset.univ.image (iwahoriSortedValues h) = Finset.univ.image h := by
  classical
  exact Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun l _ ↦ by
      rw [iwahoriSortedValues_def]; exact Finset.orderEmbOfFin_mem _ rfl l)
    (by rw [Finset.card_image_of_injective _ (iwahoriSortedValues h).injective, Finset.card_fin])

private lemma strictMono_eq_of_image_eq {m : ℕ} {f g : Fin m → ℤ} (hf : StrictMono f)
    (hg : StrictMono g) (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  funext i; suffices h : ∀ k : ℕ, ∀ i : Fin m, i.val = k → f i = g i from h i.val i rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i _
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (him ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
    obtain ⟨l, _, hl⟩ :=
      Finset.mem_image.mp (him.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ i))
    rcases lt_trichotomy j i with hji | rfl | hij
    · rw [← ih j.val (by omega) j rfl] at hj; exact absurd (hf.injective hj) hji.ne
    · exact hj.symm
    · have hli : l < i := hf.lt_iff_lt.mp (by rw [hl, ← hj]; exact hg hij)
      rw [ih l.val (by omega) l rfl] at hl; exact absurd (hg.injective hl) hli.ne

/-- Sorted level values of `lamToH L lam` recover `lam` when `lam` is strictly increasing. -/
theorem iwahoriSortedValues_lamToH {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) {lam : Fin L.length → ℤ}
    (hlam : StrictMono lam) :
    ∃ hcard : (Finset.univ.image (lamToH L lam)).card = L.length,
      ∀ l : Fin L.length,
        iwahoriSortedValues (lamToH L lam) ⟨l.val, hcard.symm ▸ l.isLt⟩ = lam l := by
  have him := image_lamToH_eq hL lam
  have hcard : (Finset.univ.image (lamToH L lam)).card = L.length := by
    rw [him, Finset.card_image_of_injective _ hlam.injective, Finset.card_fin]
  refine ⟨hcard, congrFun (strictMono_eq_of_image_eq
    (fun _ _ hab ↦ (iwahoriSortedValues _).strictMono hab) hlam (by
      conv_rhs => rw [← him, ← image_iwahoriSortedValues (lamToH L lam)]
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨l, hl⟩ ↦ ⟨⟨l.val, hcard.symm ▸ l.isLt⟩, hl⟩,
        fun ⟨l, hl⟩ ↦ ⟨⟨l.val, hcard ▸ l.isLt⟩, hl⟩⟩))⟩

private lemma iwahoriLevelPart_lamToH {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) {lam : Fin L.length → ℤ}
    (hlam : StrictMono lam) (hcard : (Finset.univ.image (lamToH L lam)).card = L.length)
    (l : Fin L.length) :
    iwahoriLevelPart (lamToH L lam) ⟨l.val, hcard.symm ▸ l.isLt⟩ = L[l] := by
  obtain ⟨_, hvals⟩ := iwahoriSortedValues_lamToH hL hlam
  ext i; rw [mem_iwahoriLevelPart_iff, hvals l]
  exact ⟨fun hi ↦ by
      obtain ⟨l', hl', _⟩ := exists_unique_block_of_isSigmaPartition hL i
      rw [lamToH_apply_of_mem hL lam hl'] at hi; obtain rfl := hlam.injective hi; exact hl',
    fun hi ↦ lamToH_apply_of_mem hL lam hi⟩

private lemma mem_foldr_take_iff {n : ℕ} (L : List (Finset (Fin n))) (k : ℕ) (i : Fin n) :
    i ∈ (L.take k).foldr (· ∪ ·) (∅ : Finset (Fin n)) ↔
      ∃ l : Fin L.length, l.val < k ∧ i ∈ L[l] := by
  rw [mem_foldr_union_iff]
  exact ⟨fun ⟨_, hS, hi⟩ ↦ by
      obtain ⟨j, hj, hje⟩ := List.mem_take_iff_getElem.mp hS
      refine ⟨⟨j, lt_of_lt_of_le hj (min_le_right _ _)⟩, lt_of_lt_of_le hj (min_le_left _ _), ?_⟩
      rwa [Fin.getElem_fin, hje],
    fun ⟨l, hlk, hi⟩ ↦ ⟨L[l], List.mem_take_iff_getElem.mpr
      ⟨l.val, lt_min hlk l.isLt, by simp only [Fin.getElem_fin]⟩, hi⟩⟩

private lemma mem_foldr_drop_iff {n : ℕ} (L : List (Finset (Fin n))) (k : ℕ) (i : Fin n) :
    i ∈ (L.drop k).foldr (· ∪ ·) (∅ : Finset (Fin n)) ↔
      ∃ l : Fin L.length, k ≤ l.val ∧ i ∈ L[l] := by
  rw [mem_foldr_union_iff]
  exact ⟨fun ⟨_, hS, hi⟩ ↦ by
      obtain ⟨j, hj, hje⟩ := List.mem_drop_iff_getElem.mp hS
      refine ⟨⟨k + j, by omega⟩, Nat.le_add_right k j, ?_⟩; rwa [Fin.getElem_fin, hje],
    fun ⟨l, hkl, hi⟩ ↦ ⟨L[l], List.mem_drop_iff_getElem.mpr
      ⟨l.val - k, by omega, by simp [show k + (l.val - k) = l.val by omega]⟩, hi⟩⟩

/-- For a $\sigma$-partition `L`, `tailCount L k` equals the cardinality of the tail union
`(L.drop k).foldr (· ∪ ·) ∅`. -/
theorem tailCount_eq_card_foldr_drop {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) (k : ℕ) :
    tailCount L k = ((L.drop k).foldr (· ∪ ·) (∅ : Finset (Fin n))).card := by
  rw [tailCount_def, card_foldr_union_eq_sum_local ((isSigmaPartition_def σ L).mp hL).2.1.drop]

/-- Matching of `iwahoriTailTriangular (lamToH L lam)` with `tailTriangular L`. -/
theorem iwahoriTailTriangular_lamToH {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) {lam : Fin L.length → ℤ}
    (hlam : StrictMono lam) (hcard : (Finset.univ.image (lamToH L lam)).card = L.length)
    (l : Fin L.length) :
    iwahoriTailTriangular (lamToH L lam) ⟨l.val, hcard.symm ▸ l.isLt⟩ =
      tailTriangular L l.val := by
  obtain ⟨_, hvals⟩ := iwahoriSortedValues_lamToH hL hlam
  rw [iwahoriTailTriangular_def, show iwahoriTailPart (lamToH L lam) ⟨l.val, hcard.symm ▸ l.isLt⟩ =
      (L.drop l.val).foldr (· ∪ ·) (∅ : Finset (Fin n)) from by
    ext i; rw [mem_iwahoriTailPart_iff, hvals l, mem_foldr_drop_iff]
    obtain ⟨l', hl', _⟩ := exists_unique_block_of_isSigmaPartition hL i
    rw [lamToH_apply_of_mem hL lam hl']
    exact ⟨fun hle ↦ ⟨l', Fin.le_def.mp (hlam.le_iff_le.mp hle), hl'⟩, fun ⟨l'', hl'', hil''⟩ ↦ by
      obtain rfl := (exists_unique_block_of_isSigmaPartition hL i).unique hil'' hl'
      exact hlam.monotone (Fin.le_def.mpr hl'')⟩,
    ← tailCount_eq_card_foldr_drop hL l.val, tailTriangular_def]

/-- Matching of `iwahoriExpInvCount (lamToH L lam)` with `partitionInversion L`. -/
theorem iwahoriExpInvCount_lamToH {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) {lam : Fin L.length → ℤ}
    (hlam : StrictMono lam) : iwahoriExpInvCount (lamToH L lam) = partitionInversion L := by
  obtain ⟨hcard, _⟩ := iwahoriSortedValues_lamToH hL hlam
  rw [iwahoriExpInvCount_eq_level_sum, partitionInversion_def, ← Fin.sum_univ_eq_sum_range,
    ← fin_sum_cast hcard]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let l : Fin L.length := ⟨a.val, hcard ▸ a.isLt⟩
  rw [show a = ⟨l.val, hcard.symm ▸ l.isLt⟩ from rfl,
    iwahoriLevelPart_lamToH hL hlam hcard l, List.getD_eq_getElem _ _ l.isLt]
  congr 2; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_foldr_take_iff]
  exact ⟨fun ⟨a', ha', hj⟩ ↦ let l' : Fin L.length := ⟨a'.val, hcard ▸ a'.isLt⟩
      ⟨l', ha', by rwa [show a' = ⟨l'.val, hcard.symm ▸ l'.isLt⟩ from rfl,
        iwahoriLevelPart_lamToH hL hlam hcard l'] at hj⟩,
    fun ⟨l', hl', hj⟩ ↦ ⟨⟨l'.val, hcard.symm ▸ l'.isLt⟩, hl',
      by rwa [iwahoriLevelPart_lamToH hL hlam hcard l']⟩⟩

/-- Matching of `iwahoriPermInvCount σ (lamToH L lam)` with `sigmaCrossing σ L`. -/
theorem iwahoriPermInvCount_lamToH {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) {lam : Fin L.length → ℤ}
    (hlam : StrictMono lam) : iwahoriPermInvCount σ (lamToH L lam) = sigmaCrossing σ L := by
  obtain ⟨hcard, _⟩ := iwahoriSortedValues_lamToH hL hlam
  rw [iwahoriPermInvCount_eq_level_sum, sigmaCrossing_def, ← Fin.sum_univ_eq_sum_range,
    ← fin_sum_cast hcard]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let l : Fin L.length := ⟨a.val, hcard ▸ a.isLt⟩
  rw [show a = ⟨l.val, hcard.symm ▸ l.isLt⟩ from rfl,
    iwahoriLevelPart_lamToH hL hlam hcard l, List.getD_eq_getElem _ _ l.isLt]
  simp only [Fin.getElem_fin]

private lemma sum_filter_le_succ {r : ℕ} (f : Fin r → ℤ) (l : Fin r) (hl : 0 < l.val) :
    (∑ j ∈ Finset.univ.filter (· ≤ l), f j) =
      (∑ j ∈ Finset.univ.filter (· ≤ ⟨l.val - 1, by omega⟩), f j) + f l := by
  rw [show Finset.univ.filter (· ≤ l) = insert l (Finset.univ.filter (· ≤ ⟨l.val - 1, by omega⟩))
    from by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_def, Fin.ext_iff]; omega,
    Finset.sum_insert (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega), add_comm]

private lemma sum_iwahoriLevelStep_prefix_local {n : ℕ} (h : Fin n → ℤ)
    (l₀ : Fin (Finset.univ.image h).card) :
    (∑ l ∈ Finset.univ.filter (· ≤ l₀), iwahoriLevelStep h l) = iwahoriSortedValues h l₀ := by
  rcases l₀ with ⟨m, hm⟩; induction m with
  | zero => rw [fin_filter_le_zero hm, Finset.sum_singleton, iwahoriLevelStep_zero]
  | succ m ih =>
    have hm0 : m < (Finset.univ.image h).card := by omega
    have hpre : (⟨(⟨m + 1, hm⟩ : Fin (Finset.univ.image h).card).val - 1, by omega⟩ :
        Fin (Finset.univ.image h).card) = ⟨m, hm0⟩ := Fin.ext rfl
    rw [sum_filter_le_succ _ ⟨m + 1, hm⟩ (Nat.succ_pos m), hpre, ih hm0, iwahoriLevelStep_def,
      ite_eq_right (Nat.succ_ne_zero m), hpre]; ring

/-- Step increments along `Fin r` assembled from a negative-block step tuple `ν : Fin k → ℤ`
and a nonnegative tail-increment tuple `m : Fin (r - k) → ℕ`. -/
def stepOfNuM {r k : ℕ} (hk : k < r) (ν : Fin k → ℤ) (m : Fin (r - k) → ℕ)
    (l : Fin r) : ℤ :=
  if hlk : l.val < k then ν ⟨l.val, hlk⟩
  else if l.val = k then (m ⟨0, Nat.sub_pos_of_lt hk⟩ : ℤ) - ∑ j : Fin k, ν j
  else (m ⟨l.val - k, by omega⟩ : ℤ) + 1

/-- Defining formula for `stepOfNuM`. -/
theorem stepOfNuM_def {r k : ℕ} (hk : k < r) (ν : Fin k → ℤ) (m : Fin (r - k) → ℕ)
    (l : Fin r) :
    stepOfNuM hk ν m l =
      if hlk : l.val < k then ν ⟨l.val, hlk⟩
      else if l.val = k then (m ⟨0, Nat.sub_pos_of_lt hk⟩ : ℤ) - ∑ j : Fin k, ν j
      else (m ⟨l.val - k, by omega⟩ : ℤ) + 1 := by rfl

/-- Prefix sums of `stepOfNuM hk ν m` giving the sorted level values on `Fin r`. -/
def lamOfNuM {r k : ℕ} (hk : k < r) (ν : Fin k → ℤ) (m : Fin (r - k) → ℕ)
    (l : Fin r) : ℤ :=
  ∑ j ∈ Finset.univ.filter (· ≤ l), stepOfNuM hk ν m j

/-- Defining formula for `lamOfNuM`. -/
theorem lamOfNuM_def {r k : ℕ} (hk : k < r) (ν : Fin k → ℤ) (m : Fin (r - k) → ℕ)
    (l : Fin r) :
    lamOfNuM hk ν m l = ∑ j ∈ Finset.univ.filter (· ≤ l), stepOfNuM hk ν m j := by rfl

/-- On negative block indices `l.val < k`, `lamOfNuM hk ν m l` equals the prefix sum of `ν`. -/
theorem lamOfNuM_lt {r k : ℕ} (hk : k < r) (ν : Fin k → ℤ) (m : Fin (r - k) → ℕ)
    {l : Fin r} (hlk : l.val < k) :
    lamOfNuM hk ν m l = ∑ j ∈ Finset.univ.filter (· ≤ (⟨l.val, hlk⟩ : Fin k)), ν j := by
  rw [lamOfNuM, sum_filter_le_cast hk.le l.val hlk]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [stepOfNuM, j.isLt]

private lemma lamOfNuM_at_k {r k : ℕ} (hk : k < r) (ν : Fin k → ℤ) (m : Fin (r - k) → ℕ) :
    lamOfNuM hk ν m ⟨k, hk⟩ = (m ⟨0, Nat.sub_pos_of_lt hk⟩ : ℤ) := by
  rw [lamOfNuM]; cases k with
  | zero => rw [fin_filter_le_zero hk, Finset.sum_singleton]; simp [stepOfNuM]
  | succ k =>
    have hprev := lamOfNuM_lt hk ν m (l := ⟨k, Nat.lt_of_succ_lt hk⟩) (Nat.lt_succ_self k)
    rw [lamOfNuM, show Finset.univ.filter (· ≤ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))) =
        Finset.univ from by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
      exact Nat.lt_succ_iff.mp j.isLt] at hprev
    have hpre : (⟨(⟨k + 1, hk⟩ : Fin r).val - 1, by omega⟩ : Fin r) =
        ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext rfl
    rw [sum_filter_le_succ _ ⟨k + 1, hk⟩ (Nat.succ_pos k), hpre, hprev]; simp [stepOfNuM]

private lemma stepOfNuM_pos {n : ℕ} {σ : Equiv.Perm (Fin n)} {L : List (Finset (Fin n))}
    {k : ℕ} (hk : k < L.length) {e : Fin n → ℤ} {ν : Fin k → ℤ}
    (hν : ν ∈ nuIndexSet σ L k e) (m : Fin (L.length - k) → ℕ)
    {l : Fin L.length} (hl : 1 ≤ l.val) : 0 < stepOfNuM hk ν m l := by
  obtain ⟨hpos, hsum⟩ := mem_nuIndexSet_iff.mp hν
  dsimp only [stepOfNuM]; split_ifs with hlk hlek
  · exact hpos ⟨l.val, hlk⟩ hl
  · have hm1 := (hsum ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩).2
    rw [show Finset.univ.filter (· ≤ (⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ : Fin k)) =
        Finset.univ from by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
      exact Nat.le_sub_one_of_lt j.isLt] at hm1
    have := Int.natCast_nonneg (m ⟨0, Nat.sub_pos_of_lt hk⟩); omega
  · have := Int.natCast_nonneg (m ⟨l.val - k, by omega⟩); omega

/-- `lamOfNuM hk ν m` is strictly increasing for any `ν ∈ nuIndexSet σ L k e`. -/
theorem strictMono_lamOfNuM {n : ℕ} {σ : Equiv.Perm (Fin n)} {L : List (Finset (Fin n))}
    {k : ℕ} (hk : k < L.length) {e : Fin n → ℤ} {ν : Fin k → ℤ}
    (hν : ν ∈ nuIndexSet σ L k e) (m : Fin (L.length - k) → ℕ) :
    StrictMono (lamOfNuM hk ν m) := by
  have step_succ (l : ℕ) (hl : l + 1 < L.length) :
      lamOfNuM hk ν m ⟨l, by omega⟩ < lamOfNuM hk ν m ⟨l + 1, hl⟩ := by
    rw [lamOfNuM, lamOfNuM, sum_filter_le_succ _ ⟨l + 1, hl⟩ (Nat.succ_pos l)]
    have := stepOfNuM_pos hk hν m (l := ⟨l + 1, hl⟩) (Nat.succ_pos l)
    change _ < (∑ j ∈ Finset.univ.filter (· ≤ (⟨l, by omega⟩ : Fin L.length)),
      stepOfNuM hk ν m j) + stepOfNuM hk ν m ⟨l + 1, hl⟩; omega
  intro a b hab
  suffices h : ∀ j : ℕ, a.val + 1 ≤ j → (hj : j < L.length) →
      lamOfNuM hk ν m a < lamOfNuM hk ν m ⟨j, hj⟩ from h b.val (Fin.lt_def.mp hab) b.isLt
  intro j hj_ge; induction j, hj_ge using Nat.le_induction with
  | base => exact step_succ a.val
  | succ j _ ih => intro hj; exact (ih (Nat.lt_of_succ_lt hj)).trans (step_succ j hj)

/-- Sign characterization: `lamOfNuM hk ν m l < 0` if and only if `l.val < k`. -/
theorem lamOfNuM_lt_zero_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {L : List (Finset (Fin n))}
    {k : ℕ} (hk : k < L.length) {e : Fin n → ℤ} {ν : Fin k → ℤ}
    (hν : ν ∈ nuIndexSet σ L k e) (m : Fin (L.length - k) → ℕ) (l : Fin L.length) :
    lamOfNuM hk ν m l < 0 ↔ l.val < k :=
  ⟨fun hlt ↦ by_contra fun hge ↦ by
    have h0 : 0 ≤ lamOfNuM hk ν m ⟨k, hk⟩ := by rw [lamOfNuM_at_k]; exact Int.natCast_nonneg _
    have := (strictMono_lamOfNuM hk hν m).monotone
      (Fin.le_def.mpr (Nat.le_of_not_lt hge) : (⟨k, hk⟩ : Fin L.length) ≤ l); omega,
   fun hlk ↦ by rw [lamOfNuM_lt hk ν m hlk]; have := (mem_nuIndexSet_iff.mp hν).2 ⟨l.val, hlk⟩
                omega⟩

/-- Level steps of `lamToH L (lamOfNuM hk ν m)` agree with `stepOfNuM hk ν m`. -/
theorem iwahoriLevelStep_lamOfNuM {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) {k : ℕ} (hk : k < L.length)
    {e : Fin n → ℤ} {ν : Fin k → ℤ} (hν : ν ∈ nuIndexSet σ L k e)
    (m : Fin (L.length - k) → ℕ)
    (hcard : (Finset.univ.image (lamToH L (lamOfNuM hk ν m))).card = L.length) (l : Fin L.length) :
    iwahoriLevelStep (lamToH L (lamOfNuM hk ν m)) ⟨l.val, hcard.symm ▸ l.isLt⟩ =
      stepOfNuM hk ν m l := by
  obtain ⟨_, hvals⟩ := iwahoriSortedValues_lamToH hL (strictMono_lamOfNuM hk hν m)
  rw [iwahoriLevelStep_def]; rcases l with ⟨_ | l', hl'⟩
  · simp only [↓reduceIte, hvals ⟨0, hl'⟩, lamOfNuM, fin_filter_le_zero hl', Finset.sum_singleton]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, hvals ⟨l' + 1, hl'⟩, lamOfNuM]
    rw [sum_filter_le_succ _ ⟨l' + 1, hl'⟩ (Nat.succ_pos l'),
      show (⟨(⟨l' + 1, hl'⟩ : Fin L.length).val - 1, by omega⟩ : Fin L.length) =
        ⟨l', Nat.lt_of_succ_lt hl'⟩ from Fin.ext rfl,
      show (⟨(⟨l' + 1, hcard.symm ▸ hl'⟩ :
          Fin (Finset.univ.image (lamToH L (lamOfNuM hk ν m))).card).val - 1, by omega⟩ :
        Fin (Finset.univ.image (lamToH L (lamOfNuM hk ν m))).card) =
        ⟨l', hcard.symm ▸ Nat.lt_of_succ_lt hl'⟩ from Fin.ext rfl,
      hvals ⟨l', Nat.lt_of_succ_lt hl'⟩, lamOfNuM, add_sub_cancel_left]

/-- Count of nonnegative entries in `lamToH L (lamOfNuM hk ν m)` equals `tailCount L k`. -/
theorem card_nonneg_lamToH {n : ℕ} {σ : Equiv.Perm (Fin n)} {L : List (Finset (Fin n))}
    (hL : IsSigmaPartition σ L) {k : ℕ} (hk : k < L.length) {e : Fin n → ℤ} {ν : Fin k → ℤ}
    (hν : ν ∈ nuIndexSet σ L k e) (m : Fin (L.length - k) → ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ 0 ≤ lamToH L (lamOfNuM hk ν m) i).card =
      tailCount L k := by
  rw [tailCount_eq_card_foldr_drop hL k]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_foldr_drop_iff]
  obtain ⟨l, hl, _⟩ := exists_unique_block_of_isSigmaPartition hL i
  rw [lamToH_apply_of_mem hL _ hl]
  exact ⟨fun hnn ↦ ⟨l, not_lt.mp fun hlt ↦
      absurd ((lamOfNuM_lt_zero_iff hk hν m l).mpr hlt) (not_lt.mpr hnn), hl⟩,
    fun ⟨l', hl', hil'⟩ ↦ by
      rw [← (exists_unique_block_of_isSigmaPartition hL i).unique hil' hl]
      exact not_lt.mp fun hlt ↦
        absurd ((lamOfNuM_lt_zero_iff hk hν m l').mp hlt) (not_lt.mpr hl')⟩

/-- Admissibility of `(σ, lamToH L (lamOfNuM hk ν m), ε)` as a contributing orbit index. -/
theorem isContribOrbitIndex_lamToH {F : Type*} [Field F] [ValuativeRel F]
    {n : ℕ} {δ : 𝒪[F]ˣ} {t : Fin (n + 1)} {e : Fin n → ℤ} (he : ∀ i : Fin n, 0 ≤ e i)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ involutionSet n) {L : List (Finset (Fin n))}
    (hL : IsSigmaPartition σ L) {k : ℕ} (hk : k < L.length) (htk : tailCount L k = t.val)
    {ν : Fin k → ℤ} (hν : ν ∈ nuIndexSet σ L k e) (m : Fin (L.length - k) → ℕ)
    {ε : Fin n → 𝒪[F]ˣ} (hε1 : ∀ i, ε i = 1 ∨ ε i = δ) (hε2 : ∀ i, σ i ≠ i → ε i = 1) :
    IsContribOrbitIndex δ t e σ (lamToH L (lamOfNuM hk ν m)) ε := by
  refine isContribOrbitIndex_iff.mpr ⟨isIwahoriRepIndex_iff.mpr
    ⟨mem_involutionSet_iff.mp hσ, lamToH_perm_invariant hL _, hε1, hε2⟩,
    (card_nonneg_lamToH hL hk hν m).trans htk, fun i ↦ ?_⟩
  obtain ⟨l, hl, _⟩ := exists_unique_block_of_isSigmaPartition hL i
  rw [lamToH_apply_of_mem hL _ hl]
  by_cases hlk : l.val < k
  · have hbound := ((mem_nuIndexSet_iff.mp hν).2 ⟨l.val, hlk⟩).1
    rw [← lamOfNuM_lt hk ν m hlk, List.getD_eq_getElem _ _ (lt_trans hlk hk)] at hbound
    have hblk := blockLowerBound_le_of_mem σ hl e
    change blockLowerBound σ L[l.val] e ≤ _ at hblk
    by_cases hlt_σ : i < σ i <;> simp only [hlt_σ, ↓reduceIte] at hblk
    · exact ⟨fun hge ↦ absurd hlt_σ (not_lt.mpr hge), fun _ ↦ by omega⟩
    · exact ⟨fun _ ↦ by omega, fun hlt ↦ absurd hlt hlt_σ⟩
  · have := not_lt.mp fun hlt ↦ hlk ((lamOfNuM_lt_zero_iff hk hν m l).mp hlt)
    have := he i; exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩

/-- Key tuple $(\sigma, L, k, \nu)$ indexing the geometric tail-series blocks for $0 < t \le n$. -/
structure ContribKey (n : ℕ) (t : Fin (n + 1)) (e : Fin n → ℤ) where
  /-- Involution $\sigma \in \mathfrak{S}_n$. -/
  σ : {σ : Equiv.Perm (Fin n) // σ ∈ involutionSet n}
  /-- Ordered $\sigma$-stable partition $L$ of $\mathrm{Fin}\, n$. -/
  L : {L : List (Finset (Fin n)) // L ∈ sigmaPartitions n σ.1}
  /-- Count $k$ of negative blocks satisfying $n^{(k)} = t$. -/
  k : {k : ℕ // k ∈ (Finset.range (L.1.length + 1)).filter (fun k ↦ tailCount L.1 k = t.val)}
  /-- Negative-block step tuple $\nu \in \{\nu\}_k^t$. -/
  ν : {ν : Fin k.1 → ℤ // ν ∈ nuIndexSet σ.1 L.1 k.1 e}

/-- Strict upper bound `K.k.1 < K.L.1.length` when `0 < t.val`. -/
theorem contribKey_k_lt {n : ℕ} {t : Fin (n + 1)} (ht : 0 < t.val) {e : Fin n → ℤ}
    (K : ContribKey n t e) : K.k.1 < K.L.1.length := by
  have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp K.k.2).1)
  have htc_eq := (Finset.mem_filter.mp K.k.2).2; by_contra hge
  have htc : tailCount K.L.1 K.k.1 = 0 := tailCount_of_length_le K.L.1 (by omega)
  omega

/-- Equivalence unpacking `ContribKey` into a nested dependent tuple. -/
def contribKeyEquiv (n : ℕ) (t : Fin (n + 1)) (e : Fin n → ℤ) :
    ContribKey n t e ≃
      (σ : {σ // σ ∈ involutionSet n}) × (L : {L // L ∈ sigmaPartitions n σ.1}) ×
      (k : {k // k ∈ (Finset.range (L.1.length + 1)).filter
        (fun k ↦ tailCount L.1 k = t.val)}) ×
      {ν // ν ∈ nuIndexSet σ.1 L.1 k.1 e} :=
  ⟨fun K ↦ ⟨K.σ, K.L, K.k, K.ν⟩, fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of the inverse map of `contribKeyEquiv`. -/
theorem contribKeyEquiv_symm_apply (n : ℕ) (t : Fin (n + 1)) (e : Fin n → ℤ)
    (p : (σ : {σ // σ ∈ involutionSet n}) × (L : {L // L ∈ sigmaPartitions n σ.1}) ×
      (k : {k // k ∈ (Finset.range (L.1.length + 1)).filter
        (fun k ↦ tailCount L.1 k = t.val)}) ×
      {ν // ν ∈ nuIndexSet σ.1 L.1 k.1 e}) :
    (contribKeyEquiv n t e).symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := by rfl

private lemma antitone_pred_iff_lt_card {r : ℕ} (P : Fin r → Prop) [DecidablePred P]
    (hP : ∀ a b : Fin r, a ≤ b → P b → P a) :
    ∀ l : Fin r, P l ↔ l.val < (Finset.univ.filter P).card := by
  have hcard_lt : ∀ m ≤ r, (Finset.univ.filter fun j : Fin r ↦ j.val < m).card = m :=
    fun m hm ↦ by rw [Finset.card_eq_sum_ones, fin_sum_filter_lt hm]; simp
  intro l; set S := Finset.univ.filter P
  refine ⟨fun hl ↦ ?_, fun hlt ↦ by_contra fun hnl ↦ ?_⟩
  · have hsub : Finset.univ.filter (fun j : Fin r ↦ j.val < l.val + 1) ⊆ S := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hP j l (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2) hl⟩
    have := (hcard_lt (l.val + 1) l.isLt).symm.trans_le (Finset.card_le_card hsub); omega
  · have hsub : S ⊆ Finset.univ.filter (fun j : Fin r ↦ j.val < l.val) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by_contra fun hge ↦ hnl (hP l j (not_lt.mp hge) (Finset.mem_filter.mp hj).2)⟩
    have := (Finset.card_le_card hsub).trans_eq (hcard_lt l.val l.isLt.le); omega

private noncomputable def orbitPartition {n : ℕ} (h : Fin n → ℤ) : List (Finset (Fin n)) :=
  List.ofFn fun l : Fin (Finset.univ.image h).card ↦ iwahoriLevelPart h l

private lemma orbitPartition_length {n : ℕ} (h : Fin n → ℤ) :
    (orbitPartition h).length = (Finset.univ.image h).card := List.length_ofFn

private noncomputable def orbitNegCount {n : ℕ} (h : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun l : Fin (Finset.univ.image h).card ↦ iwahoriSortedValues h l < 0).card

private lemma orbitPartition_isSigmaPartition {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : Fin n → ℤ)
    (hσh : ∀ i, h (σ i) = h i) : IsSigmaPartition σ (orbitPartition h) := by
  classical
  let vals := iwahoriSortedValues h; have hsurj := image_iwahoriSortedValues h
  refine (isSigmaPartition_def σ (orbitPartition h)).mpr ⟨?_, ?_, ?_, ?_⟩
  · intro S hS; obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hS
    have hm : vals l ∈ Finset.univ.image h := by
      dsimp only [vals]; rw [iwahoriSortedValues_def]; exact Finset.orderEmbOfFin_mem _ rfl l
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; exact ⟨i, mem_iwahoriLevelPart_iff.mpr hi⟩
  · rw [List.pairwise_iff_getElem]; intro a b ha hb hab
    simp only [orbitPartition, List.getElem_ofFn, Finset.disjoint_left]
    intro i hia hib; rw [mem_iwahoriLevelPart_iff] at hia hib
    exact absurd (congrArg Fin.val (vals.injective (hia.symm.trans hib))) (Nat.ne_of_lt hab)
  · intro S hS i hi; obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hS
    rw [mem_iwahoriLevelPart_iff] at hi ⊢; rw [hσh i, hi]
  · ext i; simp only [Finset.mem_univ, iff_true, mem_foldr_union_iff_exists_getElem]
    obtain ⟨l, _, hl⟩ :=
      Finset.mem_image.mp (hsurj.symm ▸ Finset.mem_image_of_mem h (Finset.mem_univ i))
    refine ⟨⟨l.val, l.isLt.trans_eq (orbitPartition_length h).symm⟩, ?_⟩
    simp only [orbitPartition, Fin.getElem_fin, List.getElem_ofFn]
    exact mem_iwahoriLevelPart_iff.mpr hl.symm

private lemma orbitNegCount_iff {n : ℕ} (h : Fin n → ℤ) (l : Fin (Finset.univ.image h).card) :
    iwahoriSortedValues h l < 0 ↔ l.val < orbitNegCount h :=
  antitone_pred_iff_lt_card (fun l ↦ iwahoriSortedValues h l < 0)
    (fun _ _ hab hb ↦ lt_of_le_of_lt ((iwahoriSortedValues h).monotone hab) hb) l

private lemma orbitNegCount_tailCount {n : ℕ} {σ : Equiv.Perm (Fin n)} {t : Fin (n + 1)}
    (h : Fin n → ℤ) (hσh : ∀ i, h (σ i) = h i)
    (htc_h : (Finset.univ.filter fun i : Fin n ↦ 0 ≤ h i).card = t.val) :
    tailCount (orbitPartition h) (orbitNegCount h) = t.val := by
  classical
  have hL := orbitPartition_isSigmaPartition h hσh
  have hL_len := orbitPartition_length h
  rw [tailCount_eq_card_foldr_drop hL (orbitNegCount h), ← htc_h]; congr 1; ext i
  rw [Finset.mem_filter, mem_foldr_drop_iff]
  obtain ⟨l, _, hl⟩ := Finset.mem_image.mp
    ((image_iwahoriSortedValues h).symm ▸ Finset.mem_image_of_mem h (Finset.mem_univ i))
  let l0 : Fin (orbitPartition h).length := ⟨l.val, l.isLt.trans_eq hL_len.symm⟩
  have hl0 : i ∈ (orbitPartition h)[l0] := by
    simp only [l0, Fin.getElem_fin, orbitPartition, List.getElem_ofFn]
    exact mem_iwahoriLevelPart_iff.mpr hl.symm
  exact ⟨fun ⟨l', hl', hil'⟩ ↦ ⟨Finset.mem_univ _, by
      have hl_eq :=
        congrArg Fin.val ((exists_unique_block_of_isSigmaPartition hL i).unique hil' hl0)
      dsimp only [l0] at hl_eq
      have hnn := not_lt.mp ((orbitNegCount_iff h l).not.mpr (by omega)); rwa [← hl]⟩,
    fun ⟨_, hnn⟩ ↦ ⟨l0, by_contra fun hlt ↦ by
      have hneg := (orbitNegCount_iff h l).mpr (not_le.mp hlt); rw [hl] at hneg; omega, hl0⟩⟩

private lemma orbitNegCount_lt_length {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {δ : 𝒪[F]ˣ} {t : Fin (n + 1)} (ht : 0 < t.val) {e : Fin n → ℤ} {σ : Equiv.Perm (Fin n)}
    {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ} (hp : IsContribOrbitIndex δ t e σ h ε) :
    orbitNegCount h < (orbitPartition h).length := by
  have hp' := isContribOrbitIndex_iff.mp hp
  have htc := orbitNegCount_tailCount h (isIwahoriRepIndex_iff.mp hp'.1).2.1 hp'.2.1
  have hk_le : orbitNegCount h ≤ (orbitPartition h).length := by
    rw [orbitPartition_length h]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)
  by_contra hge; have heq : orbitNegCount h = (orbitPartition h).length := by omega
  rw [heq, tailCount_of_length_le _ le_rfl] at htc; omega

private lemma orbitNu_mem_nuIndexSet {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {δ : 𝒪[F]ˣ} {t : Fin (n + 1)} (ht : 0 < t.val) {e : Fin n → ℤ} {σ : Equiv.Perm (Fin n)}
    {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ} (hp : IsContribOrbitIndex δ t e σ h ε) :
    (fun l : Fin (orbitNegCount h) ↦ iwahoriLevelStep h
      ⟨l.val, (lt_trans l.isLt (orbitNegCount_lt_length ht hp)).trans_eq
        (orbitPartition_length h)⟩) ∈ nuIndexSet σ (orbitPartition h) (orbitNegCount h) e := by
  have hp' := isContribOrbitIndex_iff.mp hp
  have hL := orbitPartition_isSigmaPartition h (isIwahoriRepIndex_iff.mp hp'.1).2.1
  have hk_lt := orbitNegCount_lt_length ht hp; have hL_len := orbitPartition_length h
  let ι (l : Fin (orbitNegCount h)) : Fin (Finset.univ.image h).card :=
    ⟨l.val, (lt_trans l.isLt hk_lt).trans_eq hL_len⟩
  refine mem_nuIndexSet_iff.mpr ⟨fun l hl ↦ ?_, fun l ↦ ?_⟩
  · change iwahoriLevelStep h (ι l) > 0
    have hpre : (⟨(ι l).val - 1, by omega⟩ : Fin (Finset.univ.image h).card) =
        ⟨l.val - 1, by omega⟩ := Fin.ext rfl
    rw [iwahoriLevelStep_def, ite_eq_right (Nat.ne_of_gt hl), hpre]
    have hsm := (iwahoriSortedValues h).strictMono
      (Fin.lt_def.mpr (by dsimp [ι]; omega) : ⟨l.val - 1, by omega⟩ < ι l)
    omega
  · have hν_sum : (∑ j ∈ Finset.univ.filter (· ≤ l), iwahoriLevelStep h (ι j)) =
        iwahoriSortedValues h (ι l) := by
      rw [← sum_iwahoriLevelStep_prefix_local h (ι l),
        sum_filter_le_cast (hk_lt.le.trans_eq hL_len) l.val l.isLt]
    rw [hν_sum]; have hneg := (orbitNegCount_iff h (ι l)).mpr l.isLt
    have hne : ((orbitPartition h).getD l.val ∅).Nonempty := by
      rw [List.getD_eq_getElem _ _ (lt_trans l.isLt hk_lt)]
      exact ((isSigmaPartition_def σ _).mp hL).1 _ (List.getElem_mem _)
    refine ⟨?_, by omega⟩; rw [blockLowerBound_of_nonempty σ hne]
    suffices hle : -iwahoriSortedValues h (ι l) ≤
        ((orbitPartition h).getD l.val ∅).inf' hne fun i ↦ if i < σ i then e i else e i + 1 by
      omega
    refine Finset.le_inf' hne _ fun i hi ↦ ?_
    rw [List.getD_eq_getElem _ _ (lt_trans l.isLt hk_lt)] at hi
    simp only [orbitPartition, List.getElem_ofFn, mem_iwahoriLevelPart_iff] at hi; rw [← hi]
    split_ifs with hlt_σ
    · linarith [(hp'.2.2 i).2 hlt_σ]
    · linarith [(hp'.2.2 i).1 (not_lt.mp hlt_σ)]

/-- Unit tuple $\varepsilon : \mathrm{Fin}\, n \to \mathfrak{o}_F^\times$ encoded from a
Boolean assignment on the fixed points of $\sigma$. -/
noncomputable def epsOfBool {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (δ : 𝒪[F]ˣ) (σ : Equiv.Perm (Fin n))
    (b : ↥(Finset.univ.filter fun i : Fin n ↦ σ i = i) → Bool) (i : Fin n) : 𝒪[F]ˣ :=
  if hi : σ i = i then if b ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩ then 1 else δ
  else 1

/-- Defining formula for `epsOfBool`. -/
theorem epsOfBool_def {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (δ : 𝒪[F]ˣ) (σ : Equiv.Perm (Fin n))
    (b : ↥(Finset.univ.filter fun i : Fin n ↦ σ i = i) → Bool) (i : Fin n) :
    epsOfBool δ σ b i =
      if hi : σ i = i then if b ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩ then 1 else δ
      else 1 := by rfl

/-- Values of `epsOfBool` lie in `{1, δ}` and equal `1` away from fixed points of $\sigma$. -/
theorem epsOfBool_prop {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (δ : 𝒪[F]ˣ) (σ : Equiv.Perm (Fin n))
    (b : ↥(Finset.univ.filter fun i : Fin n ↦ σ i = i) → Bool) :
    (∀ i, epsOfBool δ σ b i = 1 ∨ epsOfBool δ σ b i = δ) ∧
      (∀ i, σ i ≠ i → epsOfBool δ σ b i = 1) :=
  ⟨fun i ↦ by dsimp only [epsOfBool]; split_ifs <;> simp, fun i hi ↦ by simp [epsOfBool, hi]⟩

private lemma contribKey_ext {n : ℕ} {t : Fin (n + 1)} {e : Fin n → ℤ}
    {K₁ K₂ : ContribKey n t e} (hσ : K₁.σ.1 = K₂.σ.1) (hL : K₁.L.1 = K₂.L.1)
    (hk : K₁.k.1 = K₂.k.1) (hν : ∀ j hj1 hj2, K₁.ν.1 ⟨j, hj1⟩ = K₂.ν.1 ⟨j, hj2⟩) :
    K₁ = K₂ := by
  rcases K₁ with ⟨⟨σ₁, _⟩, ⟨L₁, _⟩, ⟨k₁, _⟩, ⟨ν₁, _⟩⟩
  rcases K₂ with ⟨⟨σ₂, _⟩, ⟨L₂, _⟩, ⟨k₂, _⟩, ⟨ν₂, _⟩⟩
  dsimp only at hσ hL hk hν; subst hσ hL hk
  obtain rfl : ν₁ = ν₂ := funext fun j ↦ hν j.val j.isLt j.isLt; rfl

private lemma contribSigma_ext {n : ℕ} {t : Fin (n + 1)} {e : Fin n → ℤ}
    {K₁ K₂ : ContribKey n t e} {m₁ : Fin (K₁.L.1.length - K₁.k.1) → ℕ}
    {m₂ : Fin (K₂.L.1.length - K₂.k.1) → ℕ}
    {b₁ : ↥(Finset.univ.filter fun i : Fin n ↦ K₁.σ.1 i = i) → Bool}
    {b₂ : ↥(Finset.univ.filter fun i : Fin n ↦ K₂.σ.1 i = i) → Bool} (hK : K₁ = K₂)
    (hm : ∀ j hj1 hj2, m₁ ⟨j, hj1⟩ = m₂ ⟨j, hj2⟩)
    (hb : ∀ i hi1 hi2, b₁ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩⟩ =
      b₂ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩⟩) :
    (⟨K₁, m₁, b₁⟩ : (K : ContribKey n t e) × (Fin (K.L.1.length - K.k.1) → ℕ) ×
      (↥(Finset.univ.filter fun i : Fin n ↦ K.σ.1 i = i) → Bool)) = ⟨K₂, m₂, b₂⟩ := by
  subst hK; obtain rfl : m₁ = m₂ := funext fun j ↦ hm j.val j.isLt j.isLt
  obtain rfl : b₁ = b₂ := funext fun ⟨i, hi⟩ ↦
    hb i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi).2; rfl

private noncomputable def contribOrbitToSigma {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {δ : 𝒪[F]ˣ} {t : Fin (n + 1)} (ht : 0 < t.val) {e : Fin n → ℤ}
    (p : {q : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
      IsContribOrbitIndex δ t e q.1 q.2.1 q.2.2}) :
    (K : ContribKey n t e) × (Fin (K.L.1.length - K.k.1) → ℕ) ×
      (↥(Finset.univ.filter fun i : Fin n ↦ K.σ.1 i = i) → Bool) :=
  let σ := p.1.1; let h := p.1.2.1; let ε := p.1.2.2
  have hp := isContribOrbitIndex_iff.mp p.2; have hidx := isIwahoriRepIndex_iff.mp hp.1
  let L := orbitPartition h; let k := orbitNegCount h; have hL_len := orbitPartition_length h
  have hk_lt : k < L.length := orbitNegCount_lt_length ht p.2
  let K : ContribKey n t e :=
    ⟨⟨σ, mem_involutionSet_iff.mpr hidx.1⟩,
     ⟨L, mem_sigmaPartitions_iff.mpr (orbitPartition_isSigmaPartition h hidx.2.1)⟩,
     ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_lt.le),
       orbitNegCount_tailCount h hidx.2.1 hp.2.1⟩⟩,
     ⟨fun l ↦ iwahoriLevelStep h ⟨l.val, (lt_trans l.isLt hk_lt).trans_eq hL_len⟩,
       orbitNu_mem_nuIndexSet ht p.2⟩⟩
  ⟨K, fun j ↦ if j.val = 0 then (iwahoriSortedValues h ⟨k, hk_lt.trans_eq hL_len⟩).toNat
     else have hj_lt : k + j.val < L.length := by have := j.isLt; dsimp only [K] at this; omega
       (iwahoriLevelStep h ⟨k + j.val, hj_lt.trans_eq hL_len⟩ - 1).toNat,
   fun i ↦ @ite Bool (ε i.1 = 1) (Classical.propDecidable _) true false⟩

private noncomputable def contribSigmaToOrbit {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {δ : 𝒪[F]ˣ} {t : Fin (n + 1)} (ht : 0 < t.val) {e : Fin n → ℤ} (he : ∀ i : Fin n, 0 ≤ e i)
    (q : (K : ContribKey n t e) × (Fin (K.L.1.length - K.k.1) → ℕ) ×
      (↥(Finset.univ.filter fun i : Fin n ↦ K.σ.1 i = i) → Bool)) :
    {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
      IsContribOrbitIndex δ t e p.1 p.2.1 p.2.2} :=
  let K := q.1; let hk := contribKey_k_lt ht K; have hε := epsOfBool_prop δ K.σ.1 q.2.2
  ⟨(K.σ.1, lamToH K.L.1 (lamOfNuM hk K.ν.1 q.2.1), epsOfBool δ K.σ.1 q.2.2),
    isContribOrbitIndex_lamToH he K.σ.2 (mem_sigmaPartitions_iff.mp K.L.2) hk
      (Finset.mem_filter.mp K.k.2).2 K.ν.2 q.2.1 hε.1 hε.2⟩

private lemma contribOrbitEquiv_left_inv {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {δ : 𝒪[F]ˣ} {t : Fin (n + 1)} (ht : 0 < t.val) {e : Fin n → ℤ}
    (he : ∀ i : Fin n, 0 ≤ e i)
    (p : {q : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
      IsContribOrbitIndex δ t e q.1 q.2.1 q.2.2}) :
    contribSigmaToOrbit ht he (contribOrbitToSigma ht p) = p := by
  classical
  rcases p with ⟨⟨σ, h, ε⟩, hp⟩
  have hp' := isContribOrbitIndex_iff.mp hp; have hidx := isIwahoriRepIndex_iff.mp hp'.1
  let L := orbitPartition h; let k := orbitNegCount h; have hL_len := orbitPartition_length h
  have hL_part := orbitPartition_isSigmaPartition h hidx.2.1
  have hk_lt : k < L.length := orbitNegCount_lt_length ht hp
  let ιL (l : Fin L.length) : Fin (Finset.univ.image h).card := ⟨l.val, l.isLt.trans_eq hL_len⟩
  let ν : Fin k → ℤ := fun l ↦ iwahoriLevelStep h (ιL ⟨l.val, lt_trans l.isLt hk_lt⟩)
  let m : Fin (L.length - k) → ℕ := fun j ↦
    if j.val = 0 then (iwahoriSortedValues h (ιL ⟨k, hk_lt⟩)).toNat
    else (iwahoriLevelStep h (ιL ⟨k + j.val, by omega⟩) - 1).toNat
  have hstep_eq : ∀ l : Fin L.length, stepOfNuM hk_lt ν m l = iwahoriLevelStep h (ιL l) := by
    intro l; dsimp only [stepOfNuM]; split_ifs with hlk hlek
    · rfl
    · have h0_eq : (m ⟨0, Nat.sub_pos_of_lt hk_lt⟩ : ℤ) =
          iwahoriSortedValues h (ιL ⟨k, hk_lt⟩) := by
        dsimp only [m]; simp only [↓reduceIte]; exact Int.toNat_of_nonneg
          (not_lt.mp ((orbitNegCount_iff h (ιL ⟨k, hk_lt⟩)).not.mpr (lt_irrefl k)))
      rw [h0_eq, show ιL l = ιL ⟨k, hk_lt⟩ from Fin.ext hlek, iwahoriLevelStep_def]
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · simp only [show (ιL ⟨k, hk_lt⟩).val = 0 from hk0, ↓reduceIte]
        rw [Finset.sum_eq_zero fun j _ ↦ absurd j.isLt (by omega), sub_zero]
      · simp only [show (ιL ⟨k, hk_lt⟩).val ≠ 0 from Nat.ne_of_gt hkpos, ↓reduceIte]
        have hsum_k : (∑ j : Fin k, ν j) = iwahoriSortedValues h (ιL ⟨k - 1, by omega⟩) := by
          rw [← sum_iwahoriLevelStep_prefix_local h (ιL ⟨k - 1, by omega⟩),
            sum_filter_le_cast (hk_lt.le.trans_eq hL_len) (k - 1) (by omega)]
          congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_iff, Fin.le_def]
          exact Nat.le_sub_one_of_lt j.isLt
        rw [hsum_k]
    · dsimp only [m]; simp only [show l.val - k ≠ 0 by omega, ↓reduceIte]
      rw [show ιL ⟨k + (l.val - k), by omega⟩ = ιL l from Fin.ext (by dsimp [ιL]; omega)]
      have hpos : 1 ≤ iwahoriLevelStep h (ιL l) := by
        rw [iwahoriLevelStep_def, ite_eq_right (by dsimp [ιL]; omega),
          show (⟨(ιL l).val - 1, by omega⟩ : Fin (Finset.univ.image h).card) =
            ιL ⟨l.val - 1, by omega⟩ from Fin.ext rfl]
        have hsm := (iwahoriSortedValues h).strictMono
          (Fin.lt_def.mpr (by dsimp [ιL]; omega) : ιL ⟨l.val - 1, by omega⟩ < ιL l)
        omega
      have := Int.toNat_of_nonneg (a := iwahoriLevelStep h (ιL l) - 1) (by omega); omega
  have hlam_eq : ∀ l : Fin L.length,
      lamOfNuM hk_lt ν m l = iwahoriSortedValues h (ιL l) := fun l ↦ by
    rw [lamOfNuM, ← sum_iwahoriLevelStep_prefix_local h (ιL l),
      sum_filter_le_cast hL_len.le l.val l.isLt]
    exact Finset.sum_congr rfl fun j _ ↦ hstep_eq j
  refine Subtype.ext (Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)))
  · obtain ⟨li, _, hli⟩ := Finset.mem_image.mp
      ((image_iwahoriSortedValues h).symm ▸ Finset.mem_image_of_mem h (Finset.mem_univ i))
    let l0 : Fin L.length := ⟨li.val, li.isLt.trans_eq hL_len.symm⟩
    have hi_in : i ∈ L[l0] := by
      simp only [l0, Fin.getElem_fin, L, orbitPartition, List.getElem_ofFn]
      exact mem_iwahoriLevelPart_iff.mpr hli.symm
    change lamToH L (lamOfNuM hk_lt ν m) i = h i
    rw [lamToH_apply_of_mem hL_part _ hi_in, hlam_eq l0, hli]
  · change epsOfBool δ σ (contribOrbitToSigma ht ⟨(σ, h, ε), hp⟩).2.2 i = ε i
    dsimp only [epsOfBool, contribOrbitToSigma]; by_cases hi : σ i = i
    · simp only [hi, ↓reduceDIte]; by_cases h1 : ε i = 1
      · simp [h1]
      · simp only [h1, ↓reduceIte, Bool.false_eq_true]
        exact (hidx.2.2.1 i).resolve_left h1 |>.symm
    · simp only [hi, ↓reduceDIte]; exact (hidx.2.2.2 i hi).symm

private lemma contribOrbitEquiv_right_inv {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) {t : Fin (n + 1)} (ht : 0 < t.val) {e : Fin n → ℤ}
    (he : ∀ i : Fin n, 0 ≤ e i)
    (q : (K : ContribKey n t e) × (Fin (K.L.1.length - K.k.1) → ℕ) ×
      (↥(Finset.univ.filter fun i : Fin n ↦ K.σ.1 i = i) → Bool)) :
    contribOrbitToSigma (F := F) (δ := δ) ht
      (contribSigmaToOrbit (F := F) (δ := δ) ht he q) = q := by
  classical
  rcases q with ⟨⟨⟨σ, hσ⟩, ⟨L, hL⟩, ⟨k, hk_mem⟩, ⟨ν, hν⟩⟩, m, b⟩
  let K : ContribKey n t e := ⟨⟨σ, hσ⟩, ⟨L, hL⟩, ⟨k, hk_mem⟩, ⟨ν, hν⟩⟩
  have hLp := mem_sigmaPartitions_iff.mp hL; let hk_lt : k < L.length := contribKey_k_lt ht K
  let h := lamToH L (lamOfNuM hk_lt ν m)
  obtain ⟨hcard, hvals⟩ := iwahoriSortedValues_lamToH hLp (strictMono_lamOfNuM hk_lt hν m)
  have hp_orb := (contribSigmaToOrbit (F := F) (δ := δ) ht he ⟨K, m, b⟩).2
  have hL'_eq : orbitPartition h = L := by
    refine List.ext_getElem (by rw [orbitPartition_length]; exact hcard) fun l _ hl2 ↦ ?_
    simp only [orbitPartition, List.getElem_ofFn]
    exact iwahoriLevelPart_lamToH hLp (strictMono_lamOfNuM hk_lt hν m) hcard ⟨l, hl2⟩
  have hk'_eq : orbitNegCount h = k := by
    have hbij : orbitNegCount h =
        (Finset.univ.filter fun l : Fin L.length ↦ lamOfNuM hk_lt ν m l < 0).card :=
      Finset.card_bij (fun l _ ↦ ⟨l.val, hcard ▸ l.isLt⟩)
        (fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h0 := (Finset.mem_filter.mp hl).2; rwa [← hvals ⟨l.val, hcard ▸ l.isLt⟩]⟩)
        (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
        fun l hl ↦ ⟨⟨l.val, hcard.symm ▸ l.isLt⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hvals l]; exact (Finset.mem_filter.mp hl).2⟩, rfl⟩
    rw [hbij, show (Finset.univ.filter fun l : Fin L.length ↦ lamOfNuM hk_lt ν m l < 0) =
        Finset.univ.filter fun l : Fin L.length ↦ l.val < k from by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lamOfNuM_lt_zero_iff hk_lt hν m l,
      Finset.card_eq_sum_ones, fin_sum_filter_lt hk_lt.le]; simp
  have hK_eq : (contribOrbitToSigma (F := F) (δ := δ) ht
      (contribSigmaToOrbit (F := F) (δ := δ) ht he ⟨K, m, b⟩)).1 = K := by
    refine contribKey_ext rfl hL'_eq hk'_eq fun j hj1 hj2 ↦ ?_
    have hj_lt : j < L.length := lt_trans hj2 hk_lt
    change iwahoriLevelStep h ⟨j, _⟩ = ν ⟨j, hj2⟩
    rw [show (⟨j, (lt_trans hj1 (orbitNegCount_lt_length ht hp_orb)).trans_eq
        (orbitPartition_length h)⟩ : Fin (Finset.univ.image h).card) =
        ⟨j, hcard.symm ▸ hj_lt⟩ from rfl,
      iwahoriLevelStep_lamOfNuM hLp hk_lt hν m hcard ⟨j, hj_lt⟩]
    dsimp only [stepOfNuM]; split_ifs with hlt <;> [rfl; exact absurd hj2 hlt]
  refine contribSigma_ext hK_eq (fun j hj1 hj2 ↦ ?_) (fun i _ hi2 ↦ ?_)
  · dsimp only [contribOrbitToSigma, contribSigmaToOrbit]; split_ifs with hj0
    · change (iwahoriSortedValues h ⟨orbitNegCount h,
        (orbitNegCount_lt_length ht hp_orb).trans_eq (orbitPartition_length h)⟩).toNat =
        m ⟨j, hj2⟩
      have hval_k := hvals ⟨k, hk_lt⟩; dsimp only at hval_k
      rw [show (⟨orbitNegCount h, (orbitNegCount_lt_length ht hp_orb).trans_eq
          (orbitPartition_length h)⟩ : Fin (Finset.univ.image h).card) =
          ⟨k, hcard.symm ▸ hk_lt⟩ from Fin.ext hk'_eq, hval_k, lamOfNuM_at_k hk_lt ν m,
        show (⟨0, Nat.sub_pos_of_lt hk_lt⟩ : Fin (L.length - k)) = ⟨j, hj2⟩ from
          Fin.ext hj0.symm, Int.toNat_natCast]
    · have hj_lt_h : orbitNegCount h + j < (orbitPartition h).length := by
        change j < (orbitPartition h).length - orbitNegCount h at hj1; omega
      have hj_lt' : k + j < L.length := by rw [← hk'_eq, ← hL'_eq]; exact hj_lt_h
      rw [show (⟨orbitNegCount h + j, hj_lt_h.trans_eq (orbitPartition_length h)⟩ :
          Fin (Finset.univ.image h).card) = ⟨k + j, hcard.symm ▸ hj_lt'⟩ from
          Fin.ext (by dsimp; omega),
        iwahoriLevelStep_lamOfNuM hLp hk_lt hν m hcard ⟨k + j, hj_lt'⟩]
      simp only [stepOfNuM, show ¬ k + j < k by omega, ↓reduceDIte, show k + j ≠ k by omega,
        ↓reduceIte, show (⟨k + j - k, by omega⟩ : Fin (L.length - k)) = ⟨j, hj2⟩ from
          Fin.ext (by dsimp; omega), add_sub_cancel_right, Int.toNat_natCast]
  · change (@ite Bool (epsOfBool δ σ b i = 1) (Classical.propDecidable _) true false) =
      b ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩⟩
    dsimp only [epsOfBool]; simp only [hi2, ↓reduceDIte]
    have h1δ : (1 : 𝒪[F]ˣ) ≠ δ := fun heq ↦ hδ ⟨1, by rw [mul_one, heq]⟩
    cases hb : b ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩⟩ <;> simp [h1δ.symm]

/-- Bijection between contributing orbit indices $(\sigma, h, \varepsilon)$ for $0 < t \le n$
and triples $(K, m, b)$ consisting of a key $K = (\sigma, L, k, \nu)$, nonnegative tail
increments $m$, and fixed-point signs $b$. -/
noncomputable def contribOrbitEquiv {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) {t : Fin (n + 1)} (ht : 0 < t.val) {e : Fin n → ℤ}
    (he : ∀ i : Fin n, 0 ≤ e i) :
    {q : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
      IsContribOrbitIndex δ t e q.1 q.2.1 q.2.2} ≃
      (K : ContribKey n t e) × (Fin (K.L.1.length - K.k.1) → ℕ) ×
        (↥(Finset.univ.filter fun i : Fin n ↦ K.σ.1 i = i) → Bool) where
  toFun := contribOrbitToSigma ht; invFun := contribSigmaToOrbit ht he
  left_inv := contribOrbitEquiv_left_inv ht he; right_inv := contribOrbitEquiv_right_inv hδ ht he

/-- Evaluation of the underlying contributing orbit index of
`(contribOrbitEquiv hδ ht he).symm q`. -/
theorem contribOrbitEquiv_symm_apply {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) {t : Fin (n + 1)} (ht : 0 < t.val) {e : Fin n → ℤ}
    (he : ∀ i : Fin n, 0 ≤ e i)
    (q : (K : ContribKey n t e) × (Fin (K.L.1.length - K.k.1) → ℕ) ×
      (↥(Finset.univ.filter fun i : Fin n ↦ K.σ.1 i = i) → Bool)) :
    ((contribOrbitEquiv (δ := δ) hδ ht he).symm q).1 =
      (q.1.σ.1, lamToH q.1.L.1 (lamOfNuM (contribKey_k_lt ht q.1) q.1.ν.1 q.2.1),
        epsOfBool δ q.1.σ.1 q.2.2) := by rfl

end LevelBijection

end Papers.arxiv_2302_04429
