module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Meszka, A. Pasotti, M. A. Pellegrini,
   "The seating couple problem in even case", arXiv:2308.16553v1,
   https://arxiv.org/abs/2308.16553v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16553.KingPrime
public import Papers.arxiv_2308_16553.PasottiPellegriniThree
public import Papers.arxiv_2308_16553.PasottiPellegriniTwo
public import Papers.arxiv_2308_16553.UniformMultiplicity

import Mathlib.Algebra.BigOperators.Fin

/-!
# Hooked Skolem Sequences and Distinct Lengths on Odd Complete Graphs

This module formalizes in Lean with standard Lean axioms hooked Skolem sequences, O'Keefe's
existence characterization for $n \equiv 2, 3 \pmod 4$, the unconditional realization of
$\{1, 2, \dots, n\}$ by a near $1$-factor of $K_{2n+1}$ in both circular and linear edge length,
the $|S| = n$ case of the Pasotti–Pellegrini theorem (`main.tex` lines 133–138, `\label{thm:MPP}`),
and the combined statement `pasottiPellegrini_thm` uniting all four cases of Theorem
`\label{thm:MPP}` from Meszka, Pasotti, and Pellegrini, *The seating couple problem in even case*
(`arXiv:2308.16553`).

## Main declarations

- `Papers.«arxiv-2308.16553».IsHookedSkolemSequence`,
  `Papers.«arxiv-2308.16553».isHookedSkolemSequence_def`,
  `Papers.«arxiv-2308.16553».isHookedSkolemSequence_iff`
- `Papers.«arxiv-2308.16553».exists_isNearOneFactor_of_isHookedSkolemSequence`,
  `Papers.«arxiv-2308.16553».exists_hookedSkolemPairs`,
  `Papers.«arxiv-2308.16553».exists_isHookedSkolemSequence_iff`
- `Papers.«arxiv-2308.16553».hookedSkolemMatching`,
  `Papers.«arxiv-2308.16553».isNearOneFactor_hookedSkolemMatching`,
  `Papers.«arxiv-2308.16553».edgeLinearLengths_hookedSkolemMatching`,
  `Papers.«arxiv-2308.16553».edgeLengths_hookedSkolemMatching`
- `Papers.«arxiv-2308.16553».exists_isNearOneFactor_icc`
- `Papers.«arxiv-2308.16553».pasottiPellegriniConjectureFor_of_card_toFinset_eq_n`,
  `Papers.«arxiv-2308.16553».pasottiPellegrini_thm`

## Source correspondence

- Introduction, Theorem 1.1 (`|S| = n` case and combined Theorem 1.1, `main.tex`
  lines 133–140): `IsHookedSkolemSequence`, `exists_hookedSkolemPairs`, `hookedSkolemMatching`,
  `exists_isNearOneFactor_icc`, `pasottiPellegriniConjectureFor_of_card_toFinset_eq_n`,
  `pasottiPellegrini_thm`.
-/

public section

namespace Papers.arxiv_2308_16553

/-! ### 1. Hooked Skolem Sequences and Near-1-Factor Induction -/

/-- A hooked Skolem sequence of order $n$ is a sequence $s : \mathrm{Fin}(2n + 1) \to \mathbb{N}$
with a hook $s(2n - 1) = 0$ at the penultimate position, in which every integer $k \in [1, n]$
occurs at two indices $i < j$ and any two occurrences $s_i = s_j = k$ with $i < j$ satisfy
$j - i = k$. -/
def IsHookedSkolemSequence (n : ℕ) (s : Fin (2 * n + 1) → ℕ) : Prop :=
  s ⟨2 * n - 1, by omega⟩ = 0 ∧
    (∀ k ∈ Finset.Icc 1 n, ∃ i j : Fin (2 * n + 1), i < j ∧ s i = k ∧ s j = k) ∧
    (∀ (i j : Fin (2 * n + 1)) (k : ℕ),
      k ∈ Finset.Icc 1 n → s i = k → s j = k → i < j → j.val - i.val = k)

/-- Unfolding lemma for `IsHookedSkolemSequence`. -/
theorem isHookedSkolemSequence_def (n : ℕ) (s : Fin (2 * n + 1) → ℕ) :
    IsHookedSkolemSequence n s =
      (s ⟨2 * n - 1, by omega⟩ = 0 ∧
        (∀ k ∈ Finset.Icc 1 n, ∃ i j : Fin (2 * n + 1), i < j ∧ s i = k ∧ s j = k) ∧
        (∀ (i j : Fin (2 * n + 1)) (k : ℕ),
          k ∈ Finset.Icc 1 n → s i = k → s j = k → i < j → j.val - i.val = k)) := by
  rfl

/-- Equivalence characterization for `IsHookedSkolemSequence`. -/
@[simp, grind =]
theorem isHookedSkolemSequence_iff {n : ℕ} {s : Fin (2 * n + 1) → ℕ} :
    IsHookedSkolemSequence n s ↔
      s ⟨2 * n - 1, by omega⟩ = 0 ∧
        (∀ k ∈ Finset.Icc 1 n, ∃ i j : Fin (2 * n + 1), i < j ∧ s i = k ∧ s j = k) ∧
        (∀ (i j : Fin (2 * n + 1)) (k : ℕ),
          k ∈ Finset.Icc 1 n → s i = k → s j = k → i < j → j.val - i.val = k) := by
  rfl

private theorem univ_fin_map_succ_eq_Icc_hooked (n : ℕ) :
    (Finset.univ : Finset (Fin n)).val.map (fun d : Fin n ↦ d.val + 1) =
      (Finset.Icc 1 n).val := by
  have hset : (Finset.univ : Finset (Fin n)).map ⟨fun d : Fin n ↦ d.val + 1,
      fun d₁ d₂ h ↦ Fin.ext (by have hd : d₁.val + 1 = d₂.val + 1 := h; omega)⟩ =
        Finset.Icc 1 n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun ⟨hx1, hxn⟩ ↦ ⟨⟨x - 1, by omega⟩, ?_⟩⟩
    · have hd' : d.val + 1 = x := hd
      have := d.isLt
      omega
    · change (x - 1) + 1 = x
      omega
  rw [← hset, Finset.map_val]
  rfl

private theorem two_mul_sum_fin_val (m : ℕ) :
    2 * ∑ i : Fin m, i.val = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    cases k with
    | zero => simp
    | succ j =>
      have : (j + 1) * j + 2 * (j + 1) = (j + 2) * (j + 1) := by
        simp [Nat.mul_add, Nat.add_mul]
        omega
      simpa [Nat.add_sub_cancel] using this

private theorem two_mul_sum_fin_val_succ (n : ℕ) :
    2 * ∑ d : Fin n, (d.val + 1) = n * (n + 1) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, mul_add, two_mul_sum_fin_val]
  cases n with
  | zero => simp
  | succ k =>
    simp [Nat.mul_add, Nat.add_mul]
    omega

private theorem injective_sumElim_of_avoiding_surj {n : ℕ}
    {a b : Fin n → Fin (2 * n + 1)}
    (havoid : ∀ x, (Sum.elim a b x).val ≠ 2 * n - 1)
    (hsurj : ∀ z : Fin (2 * n + 1), z.val ≠ 2 * n - 1 → z ∈ Set.range (Sum.elim a b)) :
    Function.Injective (Sum.elim a b) := by
  let hook : Fin (2 * n + 1) := ⟨2 * n - 1, by omega⟩
  let T : Finset (Fin (2 * n + 1)) := Finset.univ.erase hook
  let f : Fin n ⊕ Fin n → T := fun x ↦
    ⟨Sum.elim a b x, Finset.mem_erase.mpr ⟨fun h ↦ havoid x (congrArg Fin.val h),
      Finset.mem_univ _⟩⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨z, hz⟩
    have hne : z.val ≠ 2 * n - 1 := fun hval ↦
      (Finset.mem_erase.mp hz).1 (Fin.ext hval)
    rcases hsurj z hne with ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  have hcard : Fintype.card (Fin n ⊕ Fin n) = Fintype.card T := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ hook), Finset.card_univ, Fintype.card_fin]
    omega
  have hf_inj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcard⟩).1
  intro x y hxy
  exact hf_inj (Subtype.ext hxy)

/-- Every hooked Skolem sequence of order $n$ induces a near $1$-factor $F$ of $K_{2n+1}$ whose
circular and linear edge-length multisets both equal $\{1, 2, \dots, n\}$. -/
theorem exists_isNearOneFactor_of_isHookedSkolemSequence {n : ℕ} {s : Fin (2 * n + 1) → ℕ}
    (hs : IsHookedSkolemSequence n s) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph,
      IsNearOneFactor F ∧
        edgeLengths F = (Finset.Icc 1 n).val ∧
        edgeLinearLengths F = (Finset.Icc 1 n).val := by
  classical
  have hs' := isHookedSkolemSequence_iff.mp hs
  have hex : ∀ d : Fin n, ∃ p : Fin (2 * n + 1) × Fin (2 * n + 1),
      p.1 < p.2 ∧ s p.1 = d.val + 1 ∧ s p.2 = d.val + 1 := fun d ↦ by
    rcases hs'.2.1 (d.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by have := d.isLt; omega⟩) with
      ⟨i, j, hij, hsi, hsj⟩
    exact ⟨(i, j), hij, hsi, hsj⟩
  let u : Fin n → Fin (2 * n + 1) := fun d ↦ (Classical.choose (hex d)).1
  let w : Fin n → Fin (2 * n + 1) := fun d ↦ (Classical.choose (hex d)).2
  have hspec : ∀ d : Fin n, u d < w d ∧ s (u d) = d.val + 1 ∧ s (w d) = d.val + 1 :=
    fun d ↦ Classical.choose_spec (hex d)
  have hinj : Function.Injective (Sum.elim u w) := by
    rintro (d₁ | d₁) (d₂ | d₂) h
    · have hs_eq : d₁.val + 1 = d₂.val + 1 :=
        (hspec d₁).2.1.symm.trans ((congrArg s h).trans (hspec d₂).2.1)
      exact congrArg Sum.inl (Fin.ext (by omega))
    · have hs_eq : d₁.val + 1 = d₂.val + 1 :=
        (hspec d₁).2.1.symm.trans ((congrArg s h).trans (hspec d₂).2.2)
      have hd : d₁ = d₂ := Fin.ext (by omega)
      subst hd
      exact False.elim ((ne_of_lt (hspec d₁).1) h)
    · have hs_eq : d₁.val + 1 = d₂.val + 1 :=
        (hspec d₁).2.2.symm.trans ((congrArg s h).trans (hspec d₂).2.1)
      have hd : d₁ = d₂ := Fin.ext (by omega)
      subst hd
      exact False.elim ((ne_of_lt (hspec d₁).1) h.symm)
    · have hs_eq : d₁.val + 1 = d₂.val + 1 :=
        (hspec d₁).2.2.symm.trans ((congrArg s h).trans (hspec d₂).2.2)
      exact congrArg Sum.inr (Fin.ext (by omega))
  let F := subgraphOfDisjointPairs u w hinj
  have hnof : IsNearOneFactor F :=
    isNearOneFactor_subgraphOfDisjointPairs u w hinj (Fintype.card_fin n)
  have hlin : edgeLinearLengths F = (Finset.Icc 1 n).val := by
    rw [edgeLinearLengths_subgraphOfDisjointPairs]
    have hdist : ∀ d : Fin n, linearDist (u d) (w d) = d.val + 1 := fun d ↦ by
      rw [linearDist_eq_sub_of_le (hspec d).1.le]
      exact hs'.2.2 (u d) (w d) (d.val + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by have := d.isLt; omega⟩)
        (hspec d).2.1 (hspec d).2.2 (hspec d).1
    rw [Multiset.map_congr rfl fun d _ ↦ hdist d]
    exact univ_fin_map_succ_eq_Icc_hooked n
  have hcirc : edgeLengths F = (Finset.Icc 1 n).val := by
    rw [← hlin]
    apply edgeLengths_eq_edgeLinearLengths_of_forall_le
    intro d hd
    rw [hlin, Finset.mem_val, Finset.mem_Icc] at hd
    omega
  exact ⟨F, hnof, hcirc, hlin⟩

private theorem mod_four_of_isHookedSkolemSequence {n : ℕ} (hn : 1 ≤ n)
    {s : Fin (2 * n + 1) → ℕ} (hs : IsHookedSkolemSequence n s) :
    n % 4 = 2 ∨ n % 4 = 3 := by
  classical
  have hs' := isHookedSkolemSequence_iff.mp hs
  have hex : ∀ d : Fin n, ∃ p : Fin (2 * n + 1) × Fin (2 * n + 1),
      p.1 < p.2 ∧ s p.1 = d.val + 1 ∧ s p.2 = d.val + 1 := fun d ↦ by
    rcases hs'.2.1 (d.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by have := d.isLt; omega⟩) with
      ⟨i, j, hij, hsi, hsj⟩
    exact ⟨(i, j), hij, hsi, hsj⟩
  let u : Fin n → Fin (2 * n + 1) := fun d ↦ (Classical.choose (hex d)).1
  let w : Fin n → Fin (2 * n + 1) := fun d ↦ (Classical.choose (hex d)).2
  have hspec : ∀ d : Fin n, u d < w d ∧ s (u d) = d.val + 1 ∧ s (w d) = d.val + 1 :=
    fun d ↦ Classical.choose_spec (hex d)
  have hdiff : ∀ d : Fin n, (w d).val = (u d).val + (d.val + 1) := fun d ↦ by
    have hlt : (u d).val < (w d).val := (hspec d).1
    have hsub : (w d).val - (u d).val = d.val + 1 :=
      hs'.2.2 (u d) (w d) (d.val + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by have := d.isLt; omega⟩)
        (hspec d).2.1 (hspec d).2.2 (hspec d).1
    omega
  have hinj : Function.Injective (Sum.elim u w) := by
    rintro (d₁ | d₁) (d₂ | d₂) h
    · have hs_eq : d₁.val + 1 = d₂.val + 1 :=
        (hspec d₁).2.1.symm.trans ((congrArg s h).trans (hspec d₂).2.1)
      exact congrArg Sum.inl (Fin.ext (by omega))
    · have hs_eq : d₁.val + 1 = d₂.val + 1 :=
        (hspec d₁).2.1.symm.trans ((congrArg s h).trans (hspec d₂).2.2)
      have hd : d₁ = d₂ := Fin.ext (by omega)
      subst hd
      exact False.elim ((ne_of_lt (hspec d₁).1) h)
    · have hs_eq : d₁.val + 1 = d₂.val + 1 :=
        (hspec d₁).2.2.symm.trans ((congrArg s h).trans (hspec d₂).2.1)
      have hd : d₁ = d₂ := Fin.ext (by omega)
      subst hd
      exact False.elim ((ne_of_lt (hspec d₁).1) h.symm)
    · have hs_eq : d₁.val + 1 = d₂.val + 1 :=
        (hspec d₁).2.2.symm.trans ((congrArg s h).trans (hspec d₂).2.2)
      exact congrArg Sum.inr (Fin.ext (by omega))
  let hook : Fin (2 * n + 1) := ⟨2 * n - 1, by omega⟩
  let T : Finset (Fin (2 * n + 1)) := Finset.univ.erase hook
  have himg_sub : Finset.univ.image (Sum.elim u w) ⊆ T := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
    rcases x with d | d
    · have h1 : s (u d) = 0 := (congrArg s heq).trans hs'.1
      have h2 := (hspec d).2.1
      omega
    · have h1 : s (w d) = 0 := (congrArg s heq).trans hs'.1
      have h2 := (hspec d).2.2
      omega
  have himg_eq : Finset.univ.image (Sum.elim u w) = T := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ hook), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hsum_img : ∑ z ∈ T, z.val = ∑ x : Fin n ⊕ Fin n, (Sum.elim u w x).val := by
    rw [← himg_eq, Finset.sum_image (fun x _ y _ h ↦ hinj h)]
  have hsum_lhs : ∑ x : Fin n ⊕ Fin n, (Sum.elim u w x).val =
      2 * (∑ d : Fin n, (u d).val) + ∑ d : Fin n, (d.val + 1) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hw_sum : ∑ d : Fin n, (w d).val =
        (∑ d : Fin n, (u d).val) + ∑ d : Fin n, (d.val + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ ↦ hdiff d
    rw [hw_sum]
    omega
  have hsum_rhs : (∑ z ∈ T, z.val) + (2 * n - 1) = ∑ z : Fin (2 * n + 1), z.val :=
    Finset.sum_erase_add (s := (Finset.univ : Finset (Fin (2 * n + 1))))
      (f := fun z : Fin (2 * n + 1) ↦ z.val) (Finset.mem_univ hook)
  have heq : 4 * (∑ d : Fin n, (u d).val) + n * (n + 1) + 2 * (2 * n - 1) =
      (2 * n + 1) * (2 * n) := by
    have h1 := two_mul_sum_fin_val (2 * n + 1)
    have h2 := two_mul_sum_fin_val_succ n
    simp only [Nat.add_sub_cancel] at h1
    omega
  have hmod : (4 * (∑ d : Fin n, (u d).val) + n * (n + 1) + 2 * (2 * n - 1)) % 4 =
      ((2 * n + 1) * (2 * n)) % 4 := congrArg (· % 4) heq
  have hmul1 : (n * (n + 1)) % 4 = ((n % 4) * ((n + 1) % 4)) % 4 := Nat.mul_mod n (n + 1) 4
  have hmul2 : ((2 * n + 1) * (2 * n)) % 4 = (((2 * n + 1) % 4) * ((2 * n) % 4)) % 4 :=
    Nat.mul_mod (2 * n + 1) (2 * n) 4
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h1 | h2 | h3
  · have ha : (n + 1) % 4 = 1 := by omega
    have hb : (2 * n + 1) % 4 = 1 := by omega
    have hc : (2 * n) % 4 = 0 := by omega
    have hd : (2 * (2 * n - 1)) % 4 = 2 := by omega
    rw [Nat.add_mod, Nat.add_mod (4 * _), hmul1, hmul2, h0, ha, hb, hc, hd] at hmod
    omega
  · have ha : (n + 1) % 4 = 2 := by omega
    have hb : (2 * n + 1) % 4 = 3 := by omega
    have hc : (2 * n) % 4 = 2 := by omega
    have hd : (2 * (2 * n - 1)) % 4 = 2 := by omega
    rw [Nat.add_mod, Nat.add_mod (4 * _), hmul1, hmul2, h1, ha, hb, hc, hd] at hmod
    omega
  · exact Or.inl h2
  · exact Or.inr h3

private noncomputable def hookedSkolemEquiv {n : ℕ}
    (a b : Fin n → Fin (2 * n + 1))
    (havoid : ∀ x, (Sum.elim a b x).val ≠ 2 * n - 1)
    (hsurj : ∀ z : Fin (2 * n + 1), z.val ≠ 2 * n - 1 → z ∈ Set.range (Sum.elim a b)) :
    Fin n ⊕ Fin n ≃ {z : Fin (2 * n + 1) // z.val ≠ 2 * n - 1} :=
  Equiv.ofBijective
    (fun x ↦ ⟨Sum.elim a b x, havoid x⟩)
    ⟨fun _ _ h ↦ injective_sumElim_of_avoiding_surj havoid hsurj (congrArg Subtype.val h),
      fun ⟨z, hz⟩ ↦ let ⟨x, hx⟩ := hsurj z hz; ⟨x, Subtype.ext hx⟩⟩

private noncomputable def hookedSkolemSeqOfPairs {n : ℕ}
    (a b : Fin n → Fin (2 * n + 1))
    (havoid : ∀ x, (Sum.elim a b x).val ≠ 2 * n - 1)
    (hsurj : ∀ z : Fin (2 * n + 1), z.val ≠ 2 * n - 1 → z ∈ Set.range (Sum.elim a b)) :
    Fin (2 * n + 1) → ℕ :=
  fun r ↦ if hr : r.val ≠ 2 * n - 1 then
    match (hookedSkolemEquiv a b havoid hsurj).symm ⟨r, hr⟩ with
    | .inl d => d.val + 1
    | .inr d => d.val + 1
  else 0

private theorem isHookedSkolemSequence_hookedSkolemSeqOfPairs {n : ℕ}
    (a b : Fin n → Fin (2 * n + 1))
    (hdiff : ∀ d : Fin n, (b d).val = (a d).val + (d.val + 1))
    (havoid : ∀ x, (Sum.elim a b x).val ≠ 2 * n - 1)
    (hsurj : ∀ z : Fin (2 * n + 1), z.val ≠ 2 * n - 1 → z ∈ Set.range (Sum.elim a b)) :
    IsHookedSkolemSequence n (hookedSkolemSeqOfPairs a b havoid hsurj) := by
  let hook : Fin (2 * n + 1) := ⟨2 * n - 1, by omega⟩
  have hs_hook : hookedSkolemSeqOfPairs a b havoid hsurj hook = 0 := by
    simp [hookedSkolemSeqOfPairs, hook]
  have hs_eval : ∀ x : Fin n ⊕ Fin n,
      hookedSkolemSeqOfPairs a b havoid hsurj (Sum.elim a b x) =
        Sum.elim (fun d : Fin n ↦ d.val + 1) (fun d : Fin n ↦ d.val + 1) x := by
    intro x
    simp only [hookedSkolemSeqOfPairs]
    split_ifs with hr
    · have hsymm : (hookedSkolemEquiv a b havoid hsurj).symm ⟨Sum.elim a b x, hr⟩ = x :=
        (hookedSkolemEquiv a b havoid hsurj).symm_apply_apply x
      rw [hsymm]
      cases x <;> rfl
    · exact False.elim (hr (havoid x))
  rw [isHookedSkolemSequence_iff]
  refine ⟨hs_hook, fun k hk ↦ ?_, fun i j k hk hsi hsj hij ↦ ?_⟩
  · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    let d : Fin n := ⟨k - 1, by omega⟩
    have hlt : a d < b d := Fin.lt_def.mpr (by rw [hdiff d]; omega)
    refine ⟨a d, b d, hlt, ?_, ?_⟩
    · have h := hs_eval (.inl d)
      change hookedSkolemSeqOfPairs a b havoid hsurj (a d) = d.val + 1 at h
      rw [h]
      dsimp [d]
      omega
    · have h := hs_eval (.inr d)
      change hookedSkolemSeqOfPairs a b havoid hsurj (b d) = d.val + 1 at h
      rw [h]
      dsimp [d]
      omega
  · rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
    have hi_ne : i.val ≠ 2 * n - 1 := fun hval ↦ by
      have hi_eq : i = hook := Fin.ext hval
      rw [hi_eq, hs_hook] at hsi
      omega
    have hj_ne : j.val ≠ 2 * n - 1 := fun hval ↦ by
      have hj_eq : j = hook := Fin.ext hval
      rw [hj_eq, hs_hook] at hsj
      omega
    obtain ⟨x, rfl⟩ := hsurj i hi_ne
    obtain ⟨y, rfl⟩ := hsurj j hj_ne
    rw [hs_eval x] at hsi
    rw [hs_eval y] at hsj
    rcases x with d₁ | d₁ <;> rcases y with d₂ | d₂ <;> dsimp at hsi hsj
    · have hd : d₁ = d₂ := Fin.ext (by omega)
      subst hd
      exact False.elim ((lt_irrefl _) hij)
    · have hd : d₁ = d₂ := Fin.ext (by omega)
      subst hd
      change (b d₁).val - (a d₁).val = k
      rw [hdiff d₁]
      omega
    · have hd : d₁ = d₂ := Fin.ext (by omega)
      subst hd
      have hab : (b d₁).val < (a d₁).val := hij
      rw [hdiff d₁] at hab
      omega
    · have hd : d₁ = d₂ := Fin.ext (by omega)
      subst hd
      exact False.elim ((lt_irrefl _) hij)

/-! ### 2. Explicit Hooked Skolem Constructions for $n \equiv 2, 3 \pmod 4$ -/

private def hookedLeft4m2Val (m k : ℕ) : ℕ :=
  if k % 2 = 0 then 2 * m + 1 - k / 2
  else if k = 1 then 7 * m + 3
  else if k = 4 * m + 1 then 2 * m + 1
  else if k = 2 * m + 3 then 6 * m + 1
  else if k ≤ 2 * m + 1 then 6 * m - (k - 3) / 2
  else 4 * m + 3 + (4 * m - 1 - k) / 2

private theorem hookedRight4m2Val_lt {m : ℕ} (hm : 2 ≤ m) (d : Fin (4 * m + 2)) :
    hookedLeft4m2Val m (d.val + 1) + (d.val + 1) < 2 * (4 * m + 2) + 1 := by
  have hd := d.isLt
  simp only [hookedLeft4m2Val]
  split_ifs <;> omega

private def hookedLeft4m2 {m : ℕ} (hm : 2 ≤ m) (d : Fin (4 * m + 2)) :
    Fin (2 * (4 * m + 2) + 1) :=
  ⟨hookedLeft4m2Val m (d.val + 1), by have := hookedRight4m2Val_lt hm d; omega⟩

private def hookedRight4m2 {m : ℕ} (hm : 2 ≤ m) (d : Fin (4 * m + 2)) :
    Fin (2 * (4 * m + 2) + 1) :=
  ⟨hookedLeft4m2Val m (d.val + 1) + (d.val + 1), hookedRight4m2Val_lt hm d⟩

private theorem hooked4m2_avoid {m : ℕ} (hm : 2 ≤ m) :
    ∀ x, (Sum.elim (hookedLeft4m2 hm) (hookedRight4m2 hm) x).val ≠ 2 * (4 * m + 2) - 1 := by
  rintro (d | d)
  · have hd := d.isLt
    change hookedLeft4m2Val m (d.val + 1) ≠ 2 * (4 * m + 2) - 1
    simp only [hookedLeft4m2Val]
    split_ifs <;> omega
  · have hd := d.isLt
    change hookedLeft4m2Val m (d.val + 1) + (d.val + 1) ≠ 2 * (4 * m + 2) - 1
    simp only [hookedLeft4m2Val]
    split_ifs <;> omega

private theorem hooked4m2_surj {m : ℕ} (hm : 2 ≤ m) :
    ∀ z : Fin (2 * (4 * m + 2) + 1), z.val ≠ 2 * (4 * m + 2) - 1 →
      z ∈ Set.range (Sum.elim (hookedLeft4m2 hm) (hookedRight4m2 hm)) := by
  intro z hz_ne
  have hz := z.isLt
  have mkLeft : ∀ k : ℕ, 1 ≤ k → k ≤ 4 * m + 2 → hookedLeft4m2Val m k = z.val →
      z ∈ Set.range (Sum.elim (hookedLeft4m2 hm) (hookedRight4m2 hm)) := fun k hk1 hkn heq ↦
    ⟨.inl ⟨k - 1, by omega⟩, Fin.ext (by
      change hookedLeft4m2Val m (k - 1 + 1) = z.val
      rwa [Nat.sub_add_cancel hk1])⟩
  have mkRight : ∀ k : ℕ, 1 ≤ k → k ≤ 4 * m + 2 → hookedLeft4m2Val m k + k = z.val →
      z ∈ Set.range (Sum.elim (hookedLeft4m2 hm) (hookedRight4m2 hm)) := fun k hk1 hkn heq ↦
    ⟨.inr ⟨k - 1, by omega⟩, Fin.ext (by
      change hookedLeft4m2Val m (k - 1 + 1) + (k - 1 + 1) = z.val
      rwa [Nat.sub_add_cancel hk1])⟩
  by_cases h1 : z.val ≤ 2 * m
  · exact mkLeft (2 * (2 * m + 1 - z.val)) (by omega) (by omega)
      (by simp [hookedLeft4m2Val]; omega)
  · by_cases h2 : z.val = 2 * m + 1
    · exact mkLeft (4 * m + 1) (by omega) (by omega)
        (by simp [hookedLeft4m2Val]; split_ifs <;> omega)
    · by_cases h3 : z.val ≤ 4 * m + 2
      · exact mkRight (2 * (z.val - (2 * m + 1))) (by omega) (by omega)
          (by simp [hookedLeft4m2Val]; omega)
      · by_cases h4 : z.val ≤ 5 * m
        · exact mkLeft (4 * m - 1 - 2 * (z.val - (4 * m + 3))) (by omega) (by omega)
            (by simp [hookedLeft4m2Val]; split_ifs <;> omega)
        · by_cases h5 : z.val ≤ 6 * m
          · exact mkLeft (2 * (6 * m - z.val) + 3) (by omega) (by omega)
              (by simp [hookedLeft4m2Val]; split_ifs <;> omega)
          · by_cases h6 : z.val = 6 * m + 1
            · exact mkLeft (2 * m + 3) (by omega) (by omega)
                (by simp [hookedLeft4m2Val]; split_ifs <;> omega)
            · by_cases h7 : z.val = 6 * m + 2
              · exact mkRight (4 * m + 1) (by omega) (by omega)
                  (by simp [hookedLeft4m2Val]; split_ifs <;> omega)
              · by_cases h8 : z.val ≤ 7 * m + 2
                · exact mkRight (2 * (z.val - (6 * m + 3)) + 3) (by omega) (by omega)
                    (by simp [hookedLeft4m2Val]; split_ifs <;> omega)
                · by_cases h9 : z.val = 7 * m + 3
                  · exact mkLeft 1 (by omega) (by omega)
                      (by simp [hookedLeft4m2Val, h9])
                  · by_cases h10 : z.val = 7 * m + 4
                    · exact mkRight 1 (by omega) (by omega)
                        (by simp [hookedLeft4m2Val, h10])
                    · by_cases h11 : z.val ≤ 8 * m + 2
                      · exact mkRight (4 * m - 1 - 2 * (8 * m + 2 - z.val)) (by omega) (by omega)
                          (by simp [hookedLeft4m2Val]; split_ifs <;> omega)
                      · exact mkRight (2 * m + 3) (by omega) (by omega)
                          (by simp [hookedLeft4m2Val]; split_ifs <;> omega)

private def hookedLeft4m3Val (m k : ℕ) : ℕ :=
  if k % 2 = 0 then 2 * m + 1 - k / 2
  else if k = 1 then 5 * m + 3
  else if k = 4 * m + 3 then 2 * m + 1
  else if k = 2 * m + 1 then 6 * m + 5
  else if k ≤ 2 * m - 1 then 6 * m + 3 - (k - 3) / 2
  else 4 * m + 3 + (4 * m + 1 - k) / 2

private theorem hookedRight4m3Val_lt {m : ℕ} (d : Fin (4 * m + 3)) :
    hookedLeft4m3Val m (d.val + 1) + (d.val + 1) < 2 * (4 * m + 3) + 1 := by
  have hd := d.isLt
  simp only [hookedLeft4m3Val]
  split_ifs <;> omega

private def hookedLeft4m3 (m : ℕ) (d : Fin (4 * m + 3)) :
    Fin (2 * (4 * m + 3) + 1) :=
  ⟨hookedLeft4m3Val m (d.val + 1), by have := hookedRight4m3Val_lt d; omega⟩

private def hookedRight4m3 (m : ℕ) (d : Fin (4 * m + 3)) :
    Fin (2 * (4 * m + 3) + 1) :=
  ⟨hookedLeft4m3Val m (d.val + 1) + (d.val + 1), hookedRight4m3Val_lt d⟩

private theorem hooked4m3_avoid (m : ℕ) :
    ∀ x, (Sum.elim (hookedLeft4m3 m) (hookedRight4m3 m) x).val ≠ 2 * (4 * m + 3) - 1 := by
  rintro (d | d)
  · have hd := d.isLt
    change hookedLeft4m3Val m (d.val + 1) ≠ 2 * (4 * m + 3) - 1
    simp only [hookedLeft4m3Val]
    split_ifs <;> omega
  · have hd := d.isLt
    change hookedLeft4m3Val m (d.val + 1) + (d.val + 1) ≠ 2 * (4 * m + 3) - 1
    simp only [hookedLeft4m3Val]
    split_ifs <;> omega

private theorem hooked4m3_surj {m : ℕ} (hm : 1 ≤ m) :
    ∀ z : Fin (2 * (4 * m + 3) + 1), z.val ≠ 2 * (4 * m + 3) - 1 →
      z ∈ Set.range (Sum.elim (hookedLeft4m3 m) (hookedRight4m3 m)) := by
  intro z hz_ne
  have hz := z.isLt
  have mkLeft : ∀ k : ℕ, 1 ≤ k → k ≤ 4 * m + 3 → hookedLeft4m3Val m k = z.val →
      z ∈ Set.range (Sum.elim (hookedLeft4m3 m) (hookedRight4m3 m)) := fun k hk1 hkn heq ↦
    ⟨.inl ⟨k - 1, by omega⟩, Fin.ext (by
      change hookedLeft4m3Val m (k - 1 + 1) = z.val
      rwa [Nat.sub_add_cancel hk1])⟩
  have mkRight : ∀ k : ℕ, 1 ≤ k → k ≤ 4 * m + 3 → hookedLeft4m3Val m k + k = z.val →
      z ∈ Set.range (Sum.elim (hookedLeft4m3 m) (hookedRight4m3 m)) := fun k hk1 hkn heq ↦
    ⟨.inr ⟨k - 1, by omega⟩, Fin.ext (by
      change hookedLeft4m3Val m (k - 1 + 1) + (k - 1 + 1) = z.val
      rwa [Nat.sub_add_cancel hk1])⟩
  by_cases h1 : z.val ≤ 2 * m
  · exact mkLeft (2 * (2 * m + 1 - z.val)) (by omega) (by omega)
      (by simp [hookedLeft4m3Val]; omega)
  · by_cases h2 : z.val = 2 * m + 1
    · exact mkLeft (4 * m + 3) (by omega) (by omega)
        (by simp [hookedLeft4m3Val]; split_ifs <;> omega)
    · by_cases h3 : z.val ≤ 4 * m + 2
      · exact mkRight (2 * (z.val - (2 * m + 1))) (by omega) (by omega)
          (by simp [hookedLeft4m3Val]; omega)
      · by_cases h4 : z.val ≤ 5 * m + 2
        · exact mkLeft (4 * m + 1 - 2 * (z.val - (4 * m + 3))) (by omega) (by omega)
            (by simp [hookedLeft4m3Val]; split_ifs <;> omega)
        · by_cases h5 : z.val = 5 * m + 3
          · exact mkLeft 1 (by omega) (by omega)
              (by simp [hookedLeft4m3Val, h5])
          · by_cases h6 : z.val = 5 * m + 4
            · exact mkRight 1 (by omega) (by omega)
                (by simp [hookedLeft4m3Val, h6])
            · by_cases h7 : z.val ≤ 6 * m + 3
              · exact mkLeft (2 * (6 * m + 3 - z.val) + 3) (by omega) (by omega)
                  (by simp [hookedLeft4m3Val]; split_ifs <;> omega)
              · by_cases h8 : z.val = 6 * m + 4
                · exact mkRight (4 * m + 3) (by omega) (by omega)
                    (by simp [hookedLeft4m3Val]; split_ifs <;> omega)
                · by_cases h9 : z.val = 6 * m + 5
                  · exact mkLeft (2 * m + 1) (by omega) (by omega)
                      (by simp [hookedLeft4m3Val]; split_ifs <;> omega)
                  · by_cases h10 : z.val ≤ 7 * m + 4
                    · exact mkRight (2 * (z.val - (6 * m + 6)) + 3) (by omega) (by omega)
                        (by simp [hookedLeft4m3Val]; split_ifs <;> omega)
                    · by_cases h11 : z.val ≤ 8 * m + 4
                      · exact mkRight (4 * m + 1 - 2 * (8 * m + 4 - z.val)) (by omega) (by omega)
                          (by simp [hookedLeft4m3Val]; split_ifs <;> omega)
                      · exact mkRight (2 * m + 1) (by omega) (by omega)
                          (by simp [hookedLeft4m3Val]; split_ifs <;> omega)

private theorem exists_hookedSkolemPairs_avoiding (n : ℕ) (hn : n % 4 = 2 ∨ n % 4 = 3) :
    ∃ a b : Fin n → Fin (2 * n + 1),
      (∀ d : Fin n, (b d).val = (a d).val + (d.val + 1)) ∧
        (∀ x, (Sum.elim a b x).val ≠ 2 * n - 1) ∧
        (∀ z : Fin (2 * n + 1), z.val ≠ 2 * n - 1 → z ∈ Set.range (Sum.elim a b)) := by
  by_cases hn2 : n = 2
  · subst hn2
    refine ⟨![0, 2], ![1, 4], by decide, by decide, ?_⟩
    intro z hz
    fin_cases z
    · exact ⟨.inl 0, rfl⟩
    · exact ⟨.inr 0, rfl⟩
    · exact ⟨.inl 1, rfl⟩
    · exact False.elim (hz rfl)
    · exact ⟨.inr 1, rfl⟩
  · by_cases hn3 : n = 3
    · subst hn3
      refine ⟨![1, 4, 0], ![2, 6, 3], by decide, by decide, ?_⟩
      intro z hz
      fin_cases z
      · exact ⟨.inl 2, rfl⟩
      · exact ⟨.inl 0, rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 2, rfl⟩
      · exact ⟨.inl 1, rfl⟩
      · exact False.elim (hz rfl)
      · exact ⟨.inr 1, rfl⟩
    · by_cases hn6 : n = 6
      · subst hn6
        refine ⟨![3, 8, 9, 1, 2, 0], ![4, 10, 12, 5, 7, 6], by decide, by decide, ?_⟩
        intro z hz
        fin_cases z
        · exact ⟨.inl 5, rfl⟩
        · exact ⟨.inl 3, rfl⟩
        · exact ⟨.inl 4, rfl⟩
        · exact ⟨.inl 0, rfl⟩
        · exact ⟨.inr 0, rfl⟩
        · exact ⟨.inr 3, rfl⟩
        · exact ⟨.inr 5, rfl⟩
        · exact ⟨.inr 4, rfl⟩
        · exact ⟨.inl 1, rfl⟩
        · exact ⟨.inl 2, rfl⟩
        · exact ⟨.inr 1, rfl⟩
        · exact False.elim (hz rfl)
        · exact ⟨.inr 2, rfl⟩
      · rcases hn with h2 | h3
        · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 2 := ⟨n / 4, by omega⟩
          have hm2 : 2 ≤ m := by omega
          exact ⟨hookedLeft4m2 hm2, hookedRight4m2 hm2, fun _ ↦ rfl,
            hooked4m2_avoid hm2, hooked4m2_surj hm2⟩
        · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 3 := ⟨n / 4, by omega⟩
          have hm1 : 1 ≤ m := by omega
          exact ⟨hookedLeft4m3 m, hookedRight4m3 m, fun _ ↦ rfl,
            hooked4m3_avoid m, hooked4m3_surj hm1⟩

/-- Whenever $n \equiv 2, 3 \pmod 4$, there exist $n$ pairwise-disjoint endpoint pairs
$(a_d, b_d)$ in `Fin (2 * n + 1)` with linear differences $b_d - a_d = d + 1$ for every
$d \in \mathrm{Fin}\, n$. -/
theorem exists_hookedSkolemPairs (n : ℕ) (hn : n % 4 = 2 ∨ n % 4 = 3) :
    ∃ a b : Fin n → Fin (2 * n + 1),
      (∀ d : Fin n, (b d).val = (a d).val + (d.val + 1)) ∧
        Function.Injective (Sum.elim a b) := by
  rcases exists_hookedSkolemPairs_avoiding n hn with ⟨a, b, hdiff, havoid, hsurj⟩
  exact ⟨a, b, hdiff, injective_sumElim_of_avoiding_surj havoid hsurj⟩

/-- O'Keefe's theorem: for every positive integer $n \ge 1$, there exists a hooked Skolem sequence
of order $n$ if and only if $n \equiv 2 \pmod 4$ or $n \equiv 3 \pmod 4$. -/
theorem exists_isHookedSkolemSequence_iff (n : ℕ) (hn : 1 ≤ n) :
    (∃ s : Fin (2 * n + 1) → ℕ, IsHookedSkolemSequence n s) ↔ (n % 4 = 2 ∨ n % 4 = 3) := by
  refine ⟨fun ⟨_, hs⟩ ↦ mod_four_of_isHookedSkolemSequence hn hs, fun hmod ↦ ?_⟩
  rcases exists_hookedSkolemPairs_avoiding n hmod with ⟨a, b, hdiff, havoid, hsurj⟩
  exact ⟨hookedSkolemSeqOfPairs a b havoid hsurj,
    isHookedSkolemSequence_hookedSkolemSeqOfPairs a b hdiff havoid hsurj⟩

/-! ### 3. Hooked Skolem Matchings and Distinct Lengths on $K_{2n+1}$ -/

/-- Explicit near $1$-factor of $K_{2n+1}$ realizing $\{1, 2, \dots, n\}$ in both circular and
linear edge length whenever $n \equiv 2, 3 \pmod 4$. -/
noncomputable def hookedSkolemMatching (n : ℕ) (hn : n % 4 = 2 ∨ n % 4 = 3) :
    (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph :=
  let h := exists_hookedSkolemPairs n hn
  let a := Classical.choose h
  let b := Classical.choose (Classical.choose_spec h)
  have hinj : Function.Injective (Sum.elim a b) :=
    (Classical.choose_spec (Classical.choose_spec h)).2
  subgraphOfDisjointPairs a b hinj

/-- `hookedSkolemMatching n hn` is a near $1$-factor of $K_{2n+1}$. -/
theorem isNearOneFactor_hookedSkolemMatching (n : ℕ) (hn : n % 4 = 2 ∨ n % 4 = 3) :
    IsNearOneFactor (hookedSkolemMatching n hn) := by
  simp only [hookedSkolemMatching]
  exact isNearOneFactor_subgraphOfDisjointPairs _ _ _ (Fintype.card_fin n)

/-- Linear edge-length multiset of `hookedSkolemMatching n hn` is $\{1, 2, \dots, n\}$. -/
@[simp, grind =]
theorem edgeLinearLengths_hookedSkolemMatching (n : ℕ) (hn : n % 4 = 2 ∨ n % 4 = 3) :
    edgeLinearLengths (hookedSkolemMatching n hn) = (Finset.Icc 1 n).val := by
  let h := exists_hookedSkolemPairs n hn
  let a := Classical.choose h
  let b := Classical.choose (Classical.choose_spec h)
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  change edgeLinearLengths (subgraphOfDisjointPairs a b _) = _
  rw [edgeLinearLengths_subgraphOfDisjointPairs]
  have hdist : ∀ d : Fin n, linearDist (a d) (b d) = d.val + 1 := fun d ↦ by
    have hbd : (b d).val = (a d).val + (d.val + 1) := hspec.1 d
    have hle : (a d).val ≤ (b d).val := by rw [hbd]; omega
    rw [linearDist_eq_sub_of_le hle, hbd]
    omega
  rw [Multiset.map_congr rfl fun d _ ↦ hdist d]
  exact univ_fin_map_succ_eq_Icc_hooked n

/-- Circular edge-length multiset of `hookedSkolemMatching n hn` is $\{1, 2, \dots, n\}$. -/
@[simp, grind =]
theorem edgeLengths_hookedSkolemMatching (n : ℕ) (hn : n % 4 = 2 ∨ n % 4 = 3) :
    edgeLengths (hookedSkolemMatching n hn) = (Finset.Icc 1 n).val := by
  rw [← edgeLinearLengths_hookedSkolemMatching n hn]
  apply edgeLengths_eq_edgeLinearLengths_of_forall_le
  intro d hd
  rw [edgeLinearLengths_hookedSkolemMatching, Finset.mem_val, Finset.mem_Icc] at hd
  omega

/-- For every natural number $n$, the complete graph $K_{2n+1}$ admits a near $1$-factor $F$
satisfying both $\ell(F) = \{1, 2, \dots, n\}$ and $\ell(F) = \ell'(F)$. -/
theorem exists_isNearOneFactor_icc (n : ℕ) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph,
      IsNearOneFactor F ∧
        edgeLengths F = (Finset.Icc 1 n).val ∧
        edgeLengths F = edgeLinearLengths F := by
  by_cases hmod : n % 4 = 0 ∨ n % 4 = 1
  · let F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph :=
      concatSubgraph (skolemMatching n hmod) (⊥ : (SimpleGraph.completeGraph (Fin 1)).Subgraph)
    have hmatch : F.IsMatching :=
      isMatching_concatSubgraph (isPerfectMatching_skolemMatching n hmod).1 (by rintro _ ⟨⟩)
    have hlin : edgeLinearLengths F = (Finset.Icc 1 n).val := by
      simp only [F, edgeLinearLengths_concatSubgraph, edgeLinearLengths_skolemMatching,
        edgeLinearLengths_bot, add_zero]
    have hcirc : edgeLengths F = (Finset.Icc 1 n).val := by
      rw [← hlin]
      apply edgeLengths_eq_edgeLinearLengths_of_forall_le
      intro d hd
      rw [hlin, Finset.mem_val, Finset.mem_Icc] at hd
      omega
    have hcard : F.edgeSet.ncard = n := by
      rw [← card_edgeLinearLengths_eq_ncard_edgeSet, hlin, Finset.card_val, Nat.card_Icc]
      omega
    exact ⟨F, isNearOneFactor_iff.mpr ⟨hmatch, hcard⟩, hcirc, hcirc.trans hlin.symm⟩
  · have hmod' : n % 4 = 2 ∨ n % 4 = 3 := by omega
    refine ⟨hookedSkolemMatching n hmod', isNearOneFactor_hookedSkolemMatching n hmod',
      edgeLengths_hookedSkolemMatching n hmod', ?_⟩
    rw [edgeLengths_hookedSkolemMatching, edgeLinearLengths_hookedSkolemMatching]

/-! ### 4. The Maximal-Support Case of the Pasotti–Pellegrini Theorem -/

/-- The maximal-support case $|S| = n$ of the Pasotti–Pellegrini characterization on $K_{2n+1}$:
whenever $L$ consists of $n$ distinct integers in $[1, n]$, $L$ is realized by a near $1$-factor
of $K_{2n+1}$ if and only if $L$ satisfies `PasottiPellegriniDivisorCond n L`. -/
theorem pasottiPellegriniConjectureFor_of_card_toFinset_eq_n {n : ℕ} {L : Multiset ℕ}
    (hcard : L.card = n) (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ n) (hsupp : L.toFinset.card = n) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph,
        IsNearOneFactor F ∧ edgeLengths F = L) ↔
      PasottiPellegriniDivisorCond n L := by
  have hsub : L.toFinset ⊆ Finset.Icc 1 n := by
    intro x hx
    exact Finset.mem_Icc.mpr (hL x (Multiset.mem_toFinset.mp hx))
  have hfin : L.toFinset = Finset.Icc 1 n := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hsupp, Nat.card_Icc]
    omega
  have hL_eq : L = (Finset.Icc 1 n).val := by
    have hle : L.toFinset.val ≤ L := Multiset.dedup_le L
    have hcard_le : L.card ≤ L.toFinset.val.card := by
      rw [Finset.card_val, hsupp, hcard]
    have hdedup : L.toFinset.val = L := Multiset.eq_of_le_of_card_le hle hcard_le
    rw [← hdedup, hfin]
  refine ⟨fun ⟨F, hF, hFL⟩ ↦ pasottiPellegriniDivisorCond_of_isNearOneFactor hF hFL, fun _ ↦ ?_⟩
  rcases exists_isNearOneFactor_icc n with ⟨F, hF, hFL, _⟩
  exact ⟨F, hF, hFL.trans hL_eq.symm⟩

/-- **Pasotti–Pellegrini Theorem** (`\label{thm:MPP}`, `main.tex` lines 133–140): let $L$ be a
list of $n$ positive integers not exceeding $n$ and $v = 2n + 1$. Then `PasottiPellegriniConjecture`
holds at $L$ whenever the underlying set $S = L.\mathrm{toFinset}$ satisfies $|S| = 1, 2$, or
$n$, or $S = \{1, 2, t\}$ with $t \ge 3$ and $\gcd(t, 2n + 1) \ne 1$. -/
theorem pasottiPellegrini_thm {n : ℕ} {L : Multiset ℕ}
    (hcard : L.card = n) (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ n)
    (hS : L.toFinset.card = 1 ∨ L.toFinset.card = 2 ∨ L.toFinset.card = n ∨
      ∃ t : ℕ, 3 ≤ t ∧ ¬ Nat.Coprime t (2 * n + 1) ∧ L.toFinset = {1, 2, t}) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph,
        IsNearOneFactor F ∧ edgeLengths F = L) ↔
      PasottiPellegriniDivisorCond n L := by
  rcases hS with h1 | h2 | hn | ⟨t, ht3, hncop, hsupp⟩
  · exact pasottiPellegriniConjectureFor_of_card_toFinset_le_one hcard hL h1.le
  · exact pasottiPellegriniConjectureFor_of_card_toFinset_eq_two hcard hL h2
  · exact pasottiPellegriniConjectureFor_of_card_toFinset_eq_n hcard hL hn
  · exact pasottiPellegriniConjectureFor_of_one_two_not_coprime ht3 hncop hcard hL hsupp

end Papers.arxiv_2308_16553
