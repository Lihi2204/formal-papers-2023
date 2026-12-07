module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Shan, Dancheng Lu, "Regularity of
   powers of path ideals of line graphs", arXiv:2305.00670, https://arxiv.org/abs/2305.00670,
   DOI: https://doi.org/10.1080/00927872.2024.2367170. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2305_00670.Defs

import PaperLib.RingTheory.GradedResolution.DisjointSum
import PaperLib.RingTheory.GradedResolution.SplitRegularity

/-!
# Regularity Function $\Gamma(n, t)$ and Splitting Laws

Formalizes the Section 3 regularity function $\Gamma(n, t)$ and splitting lemmas of Jiawen Shan
and Dancheng Lu, *Regularity of powers of path ideals of line graphs* (`arXiv:2305.00670v3`,
`main.tex`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **The regularity function `pathIdealGamma`**: evaluates $\Gamma(n, t)$ in `ℤ` via quotient and
   remainder modulo `t + 1` (`pathIdealGamma_of_add_lt`, `pathIdealGamma_of_add_eq`), proves the
   closed-form division identity `pathIdealGamma_eq_div`, boundary values, nonnegativity and
   monotonicity for `1 ≤ t`, and the step and superadditivity identities of Lemma `\ref{f}`
   (`pathIdealGamma_sub_sub_one`, `pathIdealGamma_sub_sub_one_add`,
   `pathIdealGamma_add_le_add_add_one`).
2. **Monomial ideal support `monomialIdealSupport`**: establishes `@[simp, grind =]` laws for
   `⊥` and `⊤` and inclusion bounds for monomial spans, suprema, powers, and single variables.
3. **Short-exact-sequence and disjoint-variable regularity laws**: recalls Lemma `\ref{reg}`
   (`ses_regularity_one`, `ses_regularity_two`, `ses_regularity_three`) and Lemma `\ref{splitting}`
   (`disjoint_vars_sum_regularity`, `disjoint_vars_mul_regularity`), and proves quotient
   regularity invariance under injective variable renamings and same-ring disjoint-support
   splitting (`polyReg_quotientIdealObj_bot`, `polyReg_quotientIdealObj_rename_of_injective`,
   `polyReg_quotientIdealObj_sup_of_disjoint_monomialIdealSupport`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2305_00670

/-! ### 1. The regularity function `pathIdealGamma` and arithmetic identities -/

section PathIdealGamma

/-- Evaluation of `pathIdealGamma n t` when `n = p * (t + 1) + d` with `d < t`. -/
theorem pathIdealGamma_of_add_lt {n t p d : ℕ} (hd : d < t) (hn : n = p * (t + 1) + d) :
    pathIdealGamma n t = (p : ℤ) * ((t : ℤ) - 1) := by
  have hd_lt : d < t + 1 := Nat.lt_succ_of_lt hd
  have hdiv : n / (t + 1) = p := by
    rw [hn, Nat.add_comm (p * (t + 1)) d, Nat.add_mul_div_right _ _ (Nat.succ_pos t),
      Nat.div_eq_of_lt hd_lt, zero_add]
  have hmod : n % (t + 1) = d := by
    rw [hn, Nat.mul_comm p (t + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hd_lt]
  rw [pathIdealGamma_def, hdiv, hmod]
  simp only [hd, ↓reduceIte]

/-- Evaluation of `pathIdealGamma n t` when `n = p * (t + 1) + t`. -/
theorem pathIdealGamma_of_add_eq {n t p : ℕ} (hn : n = p * (t + 1) + t) :
    pathIdealGamma n t = ((p : ℤ) + 1) * ((t : ℤ) - 1) := by
  have hdiv : n / (t + 1) = p := by
    rw [hn, Nat.add_comm (p * (t + 1)) t, Nat.add_mul_div_right _ _ (Nat.succ_pos t),
      Nat.div_eq_of_lt (Nat.lt_succ_self t), zero_add]
  have hmod : n % (t + 1) = t := by
    rw [hn, Nat.mul_comm p (t + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self t)]
  rw [pathIdealGamma_def, hdiv, hmod]
  split_ifs with hlt
  · exact absurd hlt (lt_irrefl t)
  · rfl

/-- Closed-form division expression: `pathIdealGamma n t = ((n + 1) / (t + 1) : ℕ) * (t - 1)`. -/
@[grind =]
theorem pathIdealGamma_eq_div (n t : ℕ) :
    pathIdealGamma n t = (((n + 1) / (t + 1) : ℕ) : ℤ) * ((t : ℤ) - 1) := by
  have hdecomp : n = (n / (t + 1)) * (t + 1) + n % (t + 1) := by
    rw [mul_comm]; exact (Nat.div_add_mod n (t + 1)).symm
  have hmod_le : n % (t + 1) ≤ t :=
    Nat.lt_succ_iff.mp (Nat.mod_lt n (Nat.succ_pos t))
  rcases eq_or_lt_of_le hmod_le with hmod_eq | hmod_lt
  · rw [pathIdealGamma_of_add_eq (hdecomp.trans (by rw [hmod_eq]))]
    have hsucc : n + 1 = (n / (t + 1) + 1) * (t + 1) := by
      have h1 : n = n / (t + 1) * (t + 1) + t := hdecomp.trans (by rw [hmod_eq])
      conv_lhs => rw [h1]
      ring
    rw [hsucc, Nat.mul_div_cancel _ (Nat.succ_pos t)]
    push_cast; rfl
  · rw [pathIdealGamma_of_add_lt hmod_lt hdecomp]
    have hsucc : n + 1 = (n / (t + 1)) * (t + 1) + (n % (t + 1) + 1) := by
      conv_lhs => rw [hdecomp]
      ring
    rw [hsucc, Nat.add_comm _ (n % (t + 1) + 1),
      Nat.add_mul_div_right _ _ (Nat.succ_pos t),
      Nat.div_eq_of_lt (by omega : n % (t + 1) + 1 < t + 1), zero_add]

/-- At `t = 0`, `pathIdealGamma n 0 = -(n + 1)`. -/
@[simp, grind =]
theorem pathIdealGamma_zero_right (n : ℕ) : pathIdealGamma n 0 = -((n : ℤ) + 1) := by
  rw [pathIdealGamma_eq_div, Nat.zero_add, Nat.div_one]
  push_cast; ring

/-- At `t = 1`, `pathIdealGamma n 1 = 0`. -/
@[simp, grind =]
theorem pathIdealGamma_one_right (n : ℕ) : pathIdealGamma n 1 = 0 := by
  rw [pathIdealGamma_eq_div]; norm_num

/-- Diagonal value: `pathIdealGamma t t = t - 1`. -/
theorem pathIdealGamma_self (t : ℕ) : pathIdealGamma t t = (t : ℤ) - 1 := by
  rw [pathIdealGamma_eq_div, Nat.div_self (Nat.succ_pos t), Nat.cast_one, one_mul]

/-- When `n < t`, `pathIdealGamma n t = 0`. -/
theorem pathIdealGamma_of_lt {n t : ℕ} (ht : n < t) : pathIdealGamma n t = 0 := by
  rw [pathIdealGamma_eq_div, Nat.div_eq_of_lt (by omega : n + 1 < t + 1), Nat.cast_zero,
    zero_mul]

/-- For `1 ≤ t`, `pathIdealGamma n t` is nonnegative. -/
theorem pathIdealGamma_nonneg {n t : ℕ} (ht : 1 ≤ t) : 0 ≤ pathIdealGamma n t := by
  rw [pathIdealGamma_eq_div]
  exact mul_nonneg (Nat.cast_nonneg _) (by omega)

/-- For `1 ≤ t`, `n ↦ pathIdealGamma n t` is monotone. -/
theorem pathIdealGamma_mono {m n t : ℕ} (ht : 1 ≤ t) (hmn : m ≤ n) :
    pathIdealGamma m t ≤ pathIdealGamma n t := by
  rw [pathIdealGamma_eq_div, pathIdealGamma_eq_div]
  exact mul_le_mul_of_nonneg_right
    (Int.ofNat_le.mpr (Nat.div_le_div_right (Nat.add_le_add_right hmn 1))) (by omega)

/-- Step identity for `pathIdealGamma` (`n ≥ t + 1`, Lemma `\ref{f}`(1)):
`pathIdealGamma (n - t - 1) t = pathIdealGamma n t - (t - 1)`. -/
theorem pathIdealGamma_sub_sub_one {n t : ℕ} (ht : t + 1 ≤ n) :
    pathIdealGamma (n - t - 1) t = pathIdealGamma n t - ((t : ℤ) - 1) := by
  rw [pathIdealGamma_eq_div, pathIdealGamma_eq_div]
  have hsub : n - t - 1 + 1 = n + 1 - (t + 1) := by omega
  have hdiv : (n + 1 - (t + 1)) / (t + 1) = (n + 1) / (t + 1) - 1 := by
    have hmul : t + 1 ≤ n + 1 := by omega
    have hstep := Nat.div_eq_sub_div (Nat.succ_pos t) hmul
    change (n + 1) / (t + 1) = (n + 1 - (t + 1)) / (t + 1) + 1 at hstep
    rw [hstep, Nat.add_sub_cancel]
  have hge : 1 ≤ (n + 1) / (t + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos t)).mpr (by omega)
  rw [hsub, hdiv, Nat.cast_sub hge, Nat.cast_one]
  ring

/-- Additive shift identity for `pathIdealGamma` (`n ≥ t + 1`):
`pathIdealGamma (n - t - 1) t + t = pathIdealGamma n t + 1`. -/
theorem pathIdealGamma_sub_sub_one_add {n t : ℕ} (ht : t + 1 ≤ n) :
    pathIdealGamma (n - t - 1) t + (t : ℤ) = pathIdealGamma n t + 1 := by
  rw [pathIdealGamma_sub_sub_one ht]
  ring

/-- Superadditivity of `pathIdealGamma` (Lemma `\ref{f}`(2)): for all `a, b, t : ℕ`,
`pathIdealGamma a t + pathIdealGamma b t ≤ pathIdealGamma (a + b + 1) t`. -/
theorem pathIdealGamma_add_le_add_add_one (a b t : ℕ) :
    pathIdealGamma a t + pathIdealGamma b t ≤ pathIdealGamma (a + b + 1) t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [pathIdealGamma_zero_right]
    push_cast
    omega
  · rw [pathIdealGamma_eq_div, pathIdealGamma_eq_div, pathIdealGamma_eq_div]
    have hdiv : (a + 1) / (t + 1) + (b + 1) / (t + 1) ≤ (a + b + 1 + 1) / (t + 1) := by
      refine (Nat.le_div_iff_mul_le (Nat.succ_pos t)).mpr ?_
      rw [Nat.add_mul]
      have ha : (a + 1) / (t + 1) * (t + 1) ≤ a + 1 := Nat.div_mul_le_self (a + 1) (t + 1)
      have hb : (b + 1) / (t + 1) * (t + 1) ≤ b + 1 := Nat.div_mul_le_self (b + 1) (t + 1)
      exact (Nat.add_le_add ha hb).trans (by omega)
    have hdivZ :
        (((a + 1) / (t + 1) : ℕ) : ℤ) + (((b + 1) / (t + 1) : ℕ) : ℤ) ≤
          (((a + b + 1 + 1) / (t + 1) : ℕ) : ℤ) := by
      exact_mod_cast hdiv
    have htZ : (0 : ℤ) ≤ (t : ℤ) - 1 := by omega
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hdivZ htZ

end PathIdealGamma

/-! ### 2. Monomial ideal support API -/

section MonomialIdealSupport

variable {V R : Type*} [CommSemiring R]

private lemma eq_zero_of_mem_minimalMonomialExponents_of_subsingleton
    (hsub : Subsingleton R) {I : Ideal (MvPolynomial V R)} {α : V →₀ ℕ}
    (hα : α ∈ MvPolynomial.minimalMonomialExponents I) : α = 0 := by
  have h0 : (0 : V →₀ ℕ) ∈ MvPolynomial.monomialUpperSet I := by
    rw [MvPolynomial.mem_monomialUpperSet_iff, Subsingleton.elim (1 : R) 0,
      MvPolynomial.monomial_zero]
    exact Ideal.zero_mem _
  exact (hα.eq_of_le h0 bot_le).symm

/-- The monomial support of the zero ideal `⊥` is empty. -/
@[simp, grind =]
theorem monomialIdealSupport_bot :
    monomialIdealSupport (⊥ : Ideal (MvPolynomial V R)) = ∅ := by
  ext v
  simp only [mem_monomialIdealSupport_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro α hα hv
  rcases subsingleton_or_nontrivial R with hsub | _
  · rw [eq_zero_of_mem_minimalMonomialExponents_of_subsingleton hsub hα,
      Finsupp.support_zero] at hv
    exact Finset.notMem_empty v hv
  · have hmem := hα.prop
    rw [MvPolynomial.monomialUpperSet_bot] at hmem
    exact UpperSet.notMem_top hmem

/-- The monomial support of the unit ideal `⊤` is empty. -/
@[simp, grind =]
theorem monomialIdealSupport_top :
    monomialIdealSupport (⊤ : Ideal (MvPolynomial V R)) = ∅ := by
  ext v
  simp only [mem_monomialIdealSupport_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro α hα hv
  have h0 : (0 : V →₀ ℕ) ∈ MvPolynomial.monomialUpperSet (⊤ : Ideal (MvPolynomial V R)) := by
    rw [MvPolynomial.mem_monomialUpperSet_iff]; exact Submodule.mem_top
  have hα0 : α = 0 := (hα.eq_of_le h0 bot_le).symm
  rw [hα0, Finsupp.support_zero] at hv
  exact Finset.notMem_empty v hv

/-- If `I` is spanned by `{monomial α 1 | α ∈ B}`, then `monomialIdealSupport I` is contained
in the union of the supports of exponents in `B`. -/
theorem monomialIdealSupport_span_monomial_subset {I : Ideal (MvPolynomial V R)}
    {B : Set (V →₀ ℕ)}
    (hB : I = Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' B)) :
    monomialIdealSupport I ⊆ ⋃ α ∈ B, (α.support : Set V) := by
  intro v hv
  rw [mem_monomialIdealSupport_iff] at hv
  obtain ⟨α, hα, hvα⟩ := hv
  rcases subsingleton_or_nontrivial R with hsub | _
  · rw [eq_zero_of_mem_minimalMonomialExponents_of_subsingleton hsub hα,
      Finsupp.support_zero] at hvα
    exact False.elim (Finset.notMem_empty v hvα)
  · have hsub := MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hB hα
    exact Set.mem_iUnion₂.mpr ⟨α, hsub, hvα⟩

/-- For monomial ideals `I` and `J`, `monomialIdealSupport (I ⊔ J)` is contained in
`monomialIdealSupport I ∪ monomialIdealSupport J`. -/
theorem monomialIdealSupport_sup_subset {I J : Ideal (MvPolynomial V R)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    monomialIdealSupport (I ⊔ J) ⊆ monomialIdealSupport I ∪ monomialIdealSupport J := by
  intro v hv
  rw [mem_monomialIdealSupport_iff] at hv
  obtain ⟨α, hα, hvα⟩ := hv
  rcases subsingleton_or_nontrivial R with hsub | _
  · rw [eq_zero_of_mem_minimalMonomialExponents_of_subsingleton hsub hα,
      Finsupp.support_zero] at hvα
    exact False.elim (Finset.notMem_empty v hvα)
  · have hmem : α ∈ MvPolynomial.monomialUpperSet (I ⊔ J) := hα.prop
    rw [hI.monomialUpperSet_sup hJ] at hmem
    rcases hmem with hαI | hαJ
    · left
      refine mem_monomialIdealSupport_iff.mpr ⟨α, ⟨hαI, fun β hβI hβα ↦ ?_⟩, hvα⟩
      exact hα.le_of_le (MvPolynomial.mem_monomialUpperSet_iff.mpr (Ideal.mem_sup_left hβI)) hβα
    · right
      refine mem_monomialIdealSupport_iff.mpr ⟨α, ⟨hαJ, fun β hβJ hβα ↦ ?_⟩, hvα⟩
      exact hα.le_of_le (MvPolynomial.mem_monomialUpperSet_iff.mpr (Ideal.mem_sup_right hβJ)) hβα

private lemma exists_sum_minimal_le_of_mem_pow [Nontrivial R] {I : Ideal (MvPolynomial V R)}
    (hI : MvPolynomial.IsMonomialIdeal I) :
    ∀ (m : ℕ) (δ : V →₀ ℕ), δ ∈ MvPolynomial.monomialUpperSet (I ^ (m + 1)) →
      ∃ f : Fin (m + 1) → V →₀ ℕ,
        (∀ r, f r ∈ MvPolynomial.minimalMonomialExponents I) ∧ (∑ r, f r) ≤ δ := by
  intro m
  induction m with
  | zero =>
      intro δ hδ
      rw [zero_add, pow_one] at hδ
      obtain ⟨α, hα, hαδ⟩ := MvPolynomial.exists_minimalMonomialExponents_le hδ
      refine ⟨fun _ ↦ α, fun _ ↦ hα, ?_⟩
      simpa using hαδ
  | succ k ih =>
      intro δ hδ
      rw [pow_succ] at hδ
      obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hle⟩ :=
        ((hI.pow (k + 1)).mem_monomialUpperSet_mul_iff hI).mp hδ
      obtain ⟨f₁, hf₁, hf₁_le⟩ := ih δ₁ hδ₁
      obtain ⟨α₂, hα₂, hα₂_le⟩ := MvPolynomial.exists_minimalMonomialExponents_le hδ₂
      refine ⟨Fin.snoc f₁ α₂, fun r ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ ?_ r
        · simpa [Fin.snoc_last] using hα₂
        · intro i; simpa [Fin.snoc_castSucc] using hf₁ i
      · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
        simp only [Fin.snoc_castSucc]
        exact (add_le_add hf₁_le hα₂_le).trans hle

private lemma finsupp_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → V →₀ ℕ) (v : V) :
    (∑ r ∈ s, f r) v = ∑ r ∈ s, f r v :=
  map_sum (Finsupp.lapply v : (V →₀ ℕ) →ₗ[ℕ] ℕ) f s

private lemma fin_prod_mem_pow {I : Ideal (MvPolynomial V R)} :
    ∀ (m : ℕ) (g : Fin m → MvPolynomial V R), (∀ r, g r ∈ I) → ∏ r : Fin m, g r ∈ I ^ m
  | 0, _, _ => by simp [Ideal.one_eq_top]
  | m + 1, g, hg => by
      rw [Fin.prod_univ_castSucc, pow_succ]
      exact Ideal.mul_mem_mul (fin_prod_mem_pow m (fun r ↦ g r.castSucc) fun r ↦ hg r.castSucc)
        (hg (Fin.last m))

/-- For any monomial ideal `I` and `m : ℕ`, `monomialIdealSupport (I ^ m) ⊆ monomialIdealSupport I`.
-/
theorem monomialIdealSupport_pow_subset {I : Ideal (MvPolynomial V R)}
    (hI : MvPolynomial.IsMonomialIdeal I) (m : ℕ) :
    monomialIdealSupport (I ^ m) ⊆ monomialIdealSupport I := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, Ideal.one_eq_top, monomialIdealSupport_top]
    exact Set.empty_subset _
  · rcases subsingleton_or_nontrivial R with hsub | _
    · intro v hv
      rw [mem_monomialIdealSupport_iff] at hv
      obtain ⟨α, hα, hvα⟩ := hv
      rw [eq_zero_of_mem_minimalMonomialExponents_of_subsingleton hsub hα,
        Finsupp.support_zero] at hvα
      exact False.elim (Finset.notMem_empty v hvα)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      intro v hv
      rw [mem_monomialIdealSupport_iff] at hv ⊢
      obtain ⟨α, hα, hvα⟩ := hv
      obtain ⟨f, hf, hsum_le⟩ := exists_sum_minimal_le_of_mem_pow hI k α hα.prop
      have hsum_mem : (∑ r, f r) ∈ MvPolynomial.monomialUpperSet (I ^ (k + 1)) := by
        rw [MvPolynomial.mem_monomialUpperSet_iff]
        have hprod : MvPolynomial.monomial (∑ r : Fin (k + 1), f r) (1 : R) =
            ∏ r : Fin (k + 1), MvPolynomial.monomial (f r) (1 : R) := by
          clear hsum_le hα hvα hm
          induction k with
          | zero => simp
          | succ m ih =>
              rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc,
                ← ih (fun r ↦ f r.castSucc) (fun r ↦ hf r.castSucc),
                MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hprod]
        exact fin_prod_mem_pow (k + 1) (fun r ↦ MvPolynomial.monomial (f r) (1 : R))
          fun r ↦ (hf r).prop
      have hα_eq : α = ∑ r, f r := (hα.eq_of_le hsum_mem hsum_le).symm
      rw [hα_eq, Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hvα
      obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvα
      exact ⟨f r, hf r, Finsupp.mem_support_iff.mpr hr⟩

/-- For any variable `v : V`, `monomialIdealSupport (Ideal.span {X v}) ⊆ {v}`. -/
theorem monomialIdealSupport_span_X_subset (v : V) :
    monomialIdealSupport (Ideal.span {(MvPolynomial.X v : MvPolynomial V R)}) ⊆ {v} := by
  have hspan : Ideal.span {(MvPolynomial.X v : MvPolynomial V R)} =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' {Finsupp.single v 1}) := by
    congr 1; simp [MvPolynomial.X]
  refine (monomialIdealSupport_span_monomial_subset hspan).trans fun w hw ↦ ?_
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    Finset.mem_coe, Finsupp.mem_support_iff] at hw
  by_contra hne
  exact hw (Finsupp.single_eq_of_ne hne)

end MonomialIdealSupport

/-! ### 3. Short-exact-sequence regularity and disjoint-variable splitting laws -/

section RegularitySplitting

open CategoryTheory

universe u

variable {V V₁ V₂ W K : Type u} [Field K]

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Short-exact-sequence regularity bound and equality at the middle term (Lemma `\ref{reg}`(1)):
along `0 → X₁ → X₂ → X₃ → 0`, `polyReg X₂ ≤ max (polyReg X₁) (polyReg X₃)`, with equality whenever
`polyReg X₃ ≠ polyReg X₁ + (-1 : ℤ)`. -/
theorem ses_regularity_one [Finite V]
    {S : ShortComplex (TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V K))}
    [Module.Finite (MvPolynomial V K) S.X₁]
    [Module.Finite (MvPolynomial V K) S.X₂]
    [Module.Finite (MvPolynomial V K) S.X₃]
    (hS : S.ShortExact) :
    TauCeti.polyReg S.X₂ ≤ max (TauCeti.polyReg S.X₁) (TauCeti.polyReg S.X₃) ∧
      (TauCeti.polyReg S.X₃ ≠ TauCeti.polyReg S.X₁ + (-1 : ℤ) →
        TauCeti.polyReg S.X₂ = max (TauCeti.polyReg S.X₁) (TauCeti.polyReg S.X₃)) :=
  ⟨TauCeti.polyReg_X₂_le hS, TauCeti.polyReg_X₂_eq_max_of_ne hS⟩

/-- Short-exact-sequence regularity bound and equality at the left term (Lemma `\ref{reg}`(2)):
along `0 → X₁ → X₂ → X₃ → 0`, `polyReg X₁ ≤ max (polyReg X₂) (polyReg X₃ + 1)`, with equality
whenever `polyReg X₂ ≠ polyReg X₃`. -/
theorem ses_regularity_two [Finite V]
    {S : ShortComplex (TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V K))}
    [Module.Finite (MvPolynomial V K) S.X₁]
    [Module.Finite (MvPolynomial V K) S.X₂]
    [Module.Finite (MvPolynomial V K) S.X₃]
    (hS : S.ShortExact) :
    TauCeti.polyReg S.X₁ ≤ max (TauCeti.polyReg S.X₂) (TauCeti.polyReg S.X₃ + 1) ∧
      (TauCeti.polyReg S.X₂ ≠ TauCeti.polyReg S.X₃ →
        TauCeti.polyReg S.X₁ = max (TauCeti.polyReg S.X₂) (TauCeti.polyReg S.X₃ + 1)) :=
  ⟨TauCeti.polyReg_X₁_le hS, TauCeti.polyReg_X₁_eq_max_of_ne hS⟩

/-- Short-exact-sequence regularity bound and equality at the right term (Lemma `\ref{reg}`(3)):
along `0 → X₁ → X₂ → X₃ → 0`, `polyReg X₃ ≤ max (polyReg X₁ + (-1 : ℤ)) (polyReg X₂)`, with
equality whenever `polyReg X₁ ≠ polyReg X₂`. -/
theorem ses_regularity_three [Finite V]
    {S : ShortComplex (TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V K))}
    [Module.Finite (MvPolynomial V K) S.X₁]
    [Module.Finite (MvPolynomial V K) S.X₂]
    [Module.Finite (MvPolynomial V K) S.X₃]
    (hS : S.ShortExact) :
    TauCeti.polyReg S.X₃ ≤ max (TauCeti.polyReg S.X₁ + (-1 : ℤ)) (TauCeti.polyReg S.X₂) ∧
      (TauCeti.polyReg S.X₁ ≠ TauCeti.polyReg S.X₂ →
        TauCeti.polyReg S.X₃ = max (TauCeti.polyReg S.X₁ + (-1 : ℤ)) (TauCeti.polyReg S.X₂)) :=
  ⟨TauCeti.polyReg_X₃_le hS, TauCeti.polyReg_X₃_eq_max_of_ne hS⟩

/-- Disjoint-variable ideal-sum regularity (Lemma `\ref{splitting}`(1)):
`polyReg (S / (I₁_ext + I₂_ext)) = polyReg (S₁ / I₁) + polyReg (S₂ / I₂)`. -/
theorem disjoint_vars_sum_regularity [Finite V₁] [Finite V₂]
    (I₁ : Ideal (MvPolynomial V₁ K)) (hI₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V₁ K))
    (I₂ : Ideal (MvPolynomial V₂ K)) (hI₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V₂ K)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (V₁ ⊕ V₂) K
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((TauCeti.isHomogeneous_map_rename Sum.inl hI₁).sup
          (TauCeti.isHomogeneous_map_rename Sum.inr hI₂))) =
      TauCeti.polyReg (TauCeti.quotientIdealObj V₁ K I₁ hI₁) +
        TauCeti.polyReg (TauCeti.quotientIdealObj V₂ K I₂ hI₂) :=
  TauCeti.polyReg_quotientIdealObj_disjointSum I₁ hI₁ I₂ hI₂

/-- Disjoint-variable ideal-product regularity (Lemma `\ref{splitting}`(2)): for nonzero proper
homogeneous ideals `I₁`, `I₂` in disjoint variable sets,
`polyReg (S / (I₁_ext * I₂_ext)) = polyReg (S₁ / I₁) + polyReg (S₂ / I₂) + 1`. -/
theorem disjoint_vars_mul_regularity [Finite V₁] [Finite V₂]
    {I₁ : Ideal (MvPolynomial V₁ K)} (hI₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V₁ K))
    (hI₁bot : I₁ ≠ ⊥) (hI₁top : I₁ ≠ ⊤)
    {I₂ : Ideal (MvPolynomial V₂ K)} (hI₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V₂ K))
    (hI₂bot : I₂ ≠ ⊥) (hI₂top : I₂ ≠ ⊤) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (V₁ ⊕ V₂) K
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ *
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((TauCeti.isHomogeneous_map_rename Sum.inl hI₁).mul
          (TauCeti.isHomogeneous_map_rename Sum.inr hI₂))) =
      TauCeti.polyReg (TauCeti.quotientIdealObj V₁ K I₁ hI₁) +
        TauCeti.polyReg (TauCeti.quotientIdealObj V₂ K I₂ hI₂) + 1 :=
  TauCeti.polyReg_quotientIdealObj_disjointMul hI₁ hI₁bot hI₁top hI₂ hI₂bot hI₂top

private noncomputable def quotientBotIsoRegular' {I : Ideal (MvPolynomial V K)}
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V K)) (hIbot : I = ⊥) :
    TauCeti.quotientIdealObj V K I hI ≅
      TauCeti.GradedModuleCat.regular (𝒜 := TauCeti.mvPolynomialGrade V K) :=
  let e := RingEquiv.quotientBot (MvPolynomial V K)
  let eqv := Ideal.quotientEquivAlgOfEq K hIbot
  TauCeti.GradedModuleCat.isoMk
    { toFun := fun x ↦ e (eqv x)
      invFun := fun a ↦ eqv.symm (e.symm a)
      left_inv := fun x ↦ by simp
      right_inv := fun a ↦ by simp
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
        change e (eqv (Ideal.Quotient.mk I (r * a))) = r * e (eqv (Ideal.Quotient.mk I a))
        rw [map_mul, map_mul]; rfl } fun _ x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
    change Ideal.Quotient.mk I a ∈ (TauCeti.quotientIdealObj V K I hI).grading.piece _ ↔
      e (eqv (Ideal.Quotient.mk I a)) ∈ _
    have hev : e (eqv (Ideal.Quotient.mk I a)) = a := by
      change e (Ideal.Quotient.mk ⊥ a) = a; rfl
    rw [hev, TauCeti.mem_quotientIdealGrading_piece_iff,
      TauCeti.InternalGrading.ofDecomposition_piece]
    refine ⟨fun ⟨b, hb, hmk⟩ ↦ ?_, fun ha ↦ ⟨a, ha, rfl⟩⟩
    have hsub : b - a = 0 := (Submodule.mem_bot (R := MvPolynomial V K)).mp
      (hIbot ▸ Ideal.Quotient.eq.mp hmk)
    simpa [← sub_eq_zero.mp hsub] using hb

/-- The quotient of `MvPolynomial V K` by the zero ideal `⊥` has regularity `0`. -/
theorem polyReg_quotientIdealObj_bot [Finite V]
    (hI : (⊥ : Ideal (MvPolynomial V K)).IsHomogeneous (TauCeti.mvPolynomialGrade V K)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V K ⊥ hI) = 0 := by
  rw [TauCeti.polyReg_of_iso (quotientBotIsoRegular' hI rfl), TauCeti.polyReg_regular]

/-- Extending a homogeneous ideal along any injective variable renaming `f : V → W` preserves
quotient regularity `polyReg`. -/
theorem polyReg_quotientIdealObj_rename_of_injective [Finite V] [Finite W] {f : V → W}
    (hf : Function.Injective f) (I : Ideal (MvPolynomial V K))
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V K)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj W K
        (Ideal.map (MvPolynomial.rename f).toRingHom I)
        (TauCeti.isHomogeneous_map_rename f hI)) =
      TauCeti.polyReg (TauCeti.quotientIdealObj V K I hI) := by
  let e : V ≃ Set.range f := Equiv.ofInjective f hf
  have hcomp : (MvPolynomial.rename (R := K) (Subtype.val : Set.range f → W)).toRingHom.comp
      (MvPolynomial.rename (R := K) e).toRingHom =
      (MvPolynomial.rename (R := K) f).toRingHom :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun i ↦ by simp [e])
  have hmap :
      Ideal.map (MvPolynomial.rename (Subtype.val : Set.range f → W)).toRingHom
          (Ideal.map (MvPolynomial.rename e).toRingHom I) =
        Ideal.map (MvPolynomial.rename f).toRingHom I := by
    rw [Ideal.map_map, hcomp]
  let I' := Ideal.map (MvPolynomial.rename e).toRingHom I
  have hI' := TauCeti.isHomogeneous_map_rename e hI
  exact (TauCeti.polyReg_of_iso (eqToIso (by congr 1; exact hmap.symm))).trans
    ((TauCeti.polyReg_quotientIdealObj_rename_subtype (Set.range f) I' hI').trans
      (TauCeti.polyReg_quotientIdealObj_renameEquiv e I hI))

/-- Disjoint-monomial-support regularity splitting in a single polynomial ring: if monomial ideals
`I, J` in `MvPolynomial V K` have disjoint supports (`Disjoint (monomialIdealSupport I)
(monomialIdealSupport J)`), then `polyReg (R / (I ⊔ J)) = polyReg (R / I) + polyReg (R / J)`. -/
theorem polyReg_quotientIdealObj_sup_of_disjoint_monomialIdealSupport [Finite V]
    {I J : Ideal (MvPolynomial V K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J)
    (hdisj : Disjoint (monomialIdealSupport I) (monomialIdealSupport J)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V K (I ⊔ J)
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V K (hI.sup hJ))) =
      TauCeti.polyReg (TauCeti.quotientIdealObj V K I
          (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V K hI)) +
        TauCeti.polyReg (TauCeti.quotientIdealObj V K J
          (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V K hJ)) := by
  let G₁ : Set (MvPolynomial V K) :=
    (fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) '' MvPolynomial.minimalMonomialExponents I
  let G₂ : Set (MvPolynomial V K) :=
    (fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) '' MvPolynomial.minimalMonomialExponents J
  have hG₁_eq : Ideal.span G₁ = I := hI.eq_span_minimalMonomialExponents.symm
  have hG₂_eq : Ideal.span G₂ = J := hJ.eq_span_minimalMonomialExponents.symm
  have hG₁_sub : ∀ p ∈ G₁, (p.vars : Set V) ⊆ monomialIdealSupport I := by
    rintro _ ⟨α, hα, rfl⟩ v hv
    rw [Finset.mem_coe, MvPolynomial.vars_monomial (one_ne_zero : (1 : K) ≠ 0)] at hv
    exact mem_monomialIdealSupport_iff.mpr ⟨α, hα, hv⟩
  have hG₂_sub : ∀ p ∈ G₂, (p.vars : Set V) ⊆ monomialIdealSupport J := by
    rintro _ ⟨α, hα, rfl⟩ v hv
    rw [Finset.mem_coe, MvPolynomial.vars_monomial (one_ne_zero : (1 : K) ≠ 0)] at hv
    exact mem_monomialIdealSupport_iff.mpr ⟨α, hα, hv⟩
  have hG₁_hom : (Ideal.span G₁).IsHomogeneous (TauCeti.mvPolynomialGrade V K) :=
    hG₁_eq.symm ▸ TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V K hI
  have hG₂_hom : (Ideal.span G₂).IsHomogeneous (TauCeti.mvPolynomialGrade V K) :=
    hG₂_eq.symm ▸ TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V K hJ
  have hsplit := TauCeti.polyReg_quotientIdealObj_sup_of_disjoint_vars hdisj hG₁_sub hG₂_sub
    hG₁_hom hG₂_hom
  have hL : TauCeti.polyReg (TauCeti.quotientIdealObj V K (I ⊔ J)
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V K (hI.sup hJ))) =
      TauCeti.polyReg (TauCeti.quotientIdealObj V K (Ideal.span G₁ ⊔ Ideal.span G₂)
        (hG₁_hom.sup hG₂_hom)) :=
    TauCeti.polyReg_of_iso (eqToIso (by congr 1; exact (congrArg₂ (· ⊔ ·) hG₁_eq hG₂_eq).symm))
  have hR₁ : TauCeti.polyReg (TauCeti.quotientIdealObj V K I
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V K hI)) =
      TauCeti.polyReg (TauCeti.quotientIdealObj V K (Ideal.span G₁) hG₁_hom) :=
    TauCeti.polyReg_of_iso (eqToIso (by congr 1; exact hG₁_eq.symm))
  have hR₂ : TauCeti.polyReg (TauCeti.quotientIdealObj V K J
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V K hJ)) =
      TauCeti.polyReg (TauCeti.quotientIdealObj V K (Ideal.span G₂) hG₂_hom) :=
    TauCeti.polyReg_of_iso (eqToIso (by congr 1; exact hG₂_eq.symm))
  rw [hL, hR₁, hR₂]
  exact hsplit

end RegularitySplitting

end Papers.arxiv_2305_00670

end
