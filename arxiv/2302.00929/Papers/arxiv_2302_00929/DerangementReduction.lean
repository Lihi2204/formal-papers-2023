module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ebrahimi, "A hook formula for
   eigenvalues of k-point fixing graph", arXiv:2302.00929 (v1), https://arxiv.org/abs/2302.00929v1.
   Original paper copyright (c) 2023 Mahdi Ebrahimi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author or copyright holder is implied. See README.md.
-/

public import Papers.arxiv_2302_00929.PointFixingGraph
public import Papers.arxiv_2302_00929.SkewBranching

/-!
# Derangement Inclusion--Exclusion, Renteln's Formula, and Rencontres Character Reduction

This module formalizes the fixed-subgroup character sums, derangement inclusion--exclusion,
Renteln's derangement eigenvalue formula, and the rencontres-to-derangement
reduction from Sections 2 and 3 of Mahdi Ebrahimi, *A hook formula for eigenvalues of $k$-point
fixing graph* (`arXiv:2302.00929v1`, `main.tex`, lines 183--187 and
221--226) under standard Lean axioms, inside `namespace Papers.arxiv_2302_00929`:

1. **Fixed-set character sums and derangement inclusion--exclusion**:
   orthogonality of $\chi^\mu$ against the trivial character over $S_k$
   (`sum_spechtChar_eq_ite_indiscrete`), character sum over an embedded subgroup
   $e(S_k) \le S_n$ (`sum_spechtChar_embedOfEmbedding`), and subset inclusion--exclusion for the
   Specht character sum over derangements (`sum_derangements_spechtChar`).
2. **Renteln's derangement eigenvalue formula**:
   $$\eta_\lambda(0) = \sum_{k = 0}^n (-1)^{n - k} \frac{n!}{(n - k)!}
     \frac{f^{\lambda / (k)}}{f^\lambda}$$
   (`re_normalCayleyCharVal_derangements_spechtModuleℂ`, `pointFixingEigenval_zero_eq_renteln`).
3. **Rencontres character and eigenvalue reduction (, lines 221--225)**:
   $$\sum_{\sigma \in S(n, k)} \chi^\lambda(\sigma) =
     \binom{n}{k} \sum_{\tau \in D_{n - k}} \chi^\lambda(e_*(\tau)),$$
   yielding
   $$\eta_\lambda(k) = \frac{\binom{n}{k}}{f^\lambda}
     \sum_{\substack{\mu \vdash n - k \\ \mu \subseteq \lambda}} f^\mu \, f^{\lambda / \mu} \,
     \eta_\mu(0)$$
   for $k \le n$ (`sum_rencontres_spechtChar_eq_choose_mul`,
   `pointFixingEigenval_eq_choose_mul_sum_skew`).

## Main declarations

- `sum_spechtChar_eq_ite_indiscrete`, `sum_spechtChar_embedOfEmbedding`,
  `sum_derangements_spechtChar`: fixed-subgroup and derangement Specht character sums.
- `re_normalCayleyCharVal_derangements_spechtModuleℂ`, `pointFixingEigenval_zero_eq_renteln`:
  alternating skew-tableau formula for $\eta_\lambda(0)$.
- `sum_rencontres_spechtChar_eq_choose_mul`, `pointFixingEigenval_eq_choose_mul_sum_skew`:
  rencontres-to-derangement character and eigenvalue reductions.

## Source correspondence

- `main.tex`:
  -  (Section 2, lines 183--187): `sum_spechtChar_eq_ite_indiscrete`,
    `sum_spechtChar_embedOfEmbedding`, `sum_derangements_spechtChar`,
    `re_normalCayleyCharVal_derangements_spechtModuleℂ`, `pointFixingEigenval_zero_eq_renteln`.
  - Proof of  (Section 3, lines 221--225):
    `sum_rencontres_spechtChar_eq_choose_mul`, `pointFixingEigenval_eq_choose_mul_sum_skew`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00929

open SimpleGraph TauCeti
open scoped BigOperators Nat

/-! ### 1. Fixed-Set Character Sums and Inclusion--Exclusion over Derangements -/

section DerangementCharacterSum

/-- **Specht character sum over $S_k$**: summing $\chi^\mu$ over all $\tau \in S_k$ yields $k!$
for the trivial partition $\mu = (k)$ and $0$ for every other partition $\mu \vdash k$. -/
theorem sum_spechtChar_eq_ite_indiscrete {k : ℕ} (μ : k.Partition) :
    ∑ τ : Equiv.Perm (Fin k), spechtChar μ τ =
      if μ = Nat.Partition.indiscrete k then (k ! : ℤ) else 0 := by
  let _ : Invertible (Nat.card (Equiv.Perm (Fin k)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have horth := ClassFunction.characterPairing_ofFDRep_orthonormal
    (spechtModuleℂ μ) (spechtModuleℂ (Nat.Partition.indiscrete k))
  have hfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [ClassFunction.characterPairing_ofFDRep, spechtModuleℂ_iso_iff, Nat.card_perm, Nat.card_fin,
    inv_mul_eq_iff_eq_mul₀ hfac] at horth
  have hsum : ∑ g : Equiv.Perm (Fin k),
      (spechtModuleℂ μ).character g *
        (spechtModuleℂ (Nat.Partition.indiscrete k)).character g⁻¹ =
      ((∑ τ : Equiv.Perm (Fin k), spechtChar μ τ : ℤ) : ℂ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [character_spechtModuleℂ_intCast, character_spechtModuleℂ_intCast,
      spechtChar_indiscrete, Int.cast_one, mul_one]
  rw [hsum] at horth
  refine Int.cast_injective (α := ℂ) ?_
  rw [horth]; split_ifs <;> simp

/-- **Specht character sum over an embedded $S_k \le S_n$**: for $k \le n$, $\lambda \vdash n$, and
any injection $e : \mathrm{Fin}\, k \hookrightarrow \mathrm{Fin}\, n$,
$$\sum_{\tau \in S_k} \chi^\lambda(e_*(\tau)) = k! \, f^{\lambda / (k)}.$$ -/
theorem sum_spechtChar_embedOfEmbedding {k n : ℕ} (hk : k ≤ n) (lam : n.Partition)
    (e : Fin k ↪ Fin n) :
    ∑ τ : Equiv.Perm (Fin k), spechtChar lam (Equiv.Perm.embedOfEmbedding e τ) =
      (k ! : ℤ) *
        (Fintype.card (SkewStandardYoungTableau
          (YoungDiagram.horizontal k) (YoungDiagram.ofPartition lam)) : ℤ) := by
  simp_rw [spechtChar_embedOfEmbedding_eq_sum hk lam e]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_spechtChar_eq_ite_indiscrete, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (Nat.Partition.indiscrete k)]
  · rw [ite_eq_left rfl, YoungDiagram.ofPartition_indiscrete_eq_horizontal, mul_comm]
  · exact fun _ _ hne ↦ ite_eq_right hne
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private noncomputable def finsetSupportEmbedding {n m : ℕ} (t : Finset (Fin n))
    (ht : t.card = m) : Fin m ↪ Fin n :=
  (t.equivFinOfCardEq ht).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ t))

private theorem mem_range_finsetSupportEmbedding {n m : ℕ} {t : Finset (Fin n)}
    (ht : t.card = m) (x : Fin n) :
    x ∈ Set.range (finsetSupportEmbedding t ht) ↔ x ∈ t :=
  ⟨by rintro ⟨i, rfl⟩; exact ((t.equivFinOfCardEq ht).symm i).2,
   fun hx ↦ ⟨t.equivFinOfCardEq ht ⟨x, hx⟩, by simp [finsetSupportEmbedding]⟩⟩

private theorem apply_mem_of_support_subset {n : ℕ} {t : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hsupp : σ.support ⊆ t) {x : Fin n} (hx : x ∈ t) : σ x ∈ t := by
  by_contra hnot
  have hfix : σ (σ x) = σ x := Equiv.Perm.notMem_support.mp (fun hm ↦ hnot (hsupp hm))
  exact hnot ((σ.injective hfix).symm ▸ hx)

private theorem image_embedOfEmbedding_univ_eq_filter_support_subset {n m : ℕ}
    (t : Finset (Fin n)) (ht : t.card = m) :
    (Finset.univ : Finset (Equiv.Perm (Fin m))).image
        (Equiv.Perm.embedOfEmbedding (finsetSupportEmbedding t ht)) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.support ⊆ t) := by
  classical
  let eqv := t.equivFinOfCardEq ht
  let emb := finsetSupportEmbedding t ht
  ext σ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  refine ⟨?_, fun hsupp ↦ ?_⟩
  · rintro ⟨τ, rfl⟩ x hx; by_contra hxnot
    exact (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.embedOfEmbedding_apply_of_notMem emb τ
      (mt (mem_range_finsetSupportEmbedding ht x).mp hxnot))
  · have hsupp_inv : σ⁻¹.support ⊆ t := by rwa [Equiv.Perm.support_inv]
    let σ_sub : Equiv.Perm ↥t :=
      { toFun := fun x ↦ ⟨σ x.1, apply_mem_of_support_subset hsupp x.2⟩
        invFun := fun x ↦ ⟨σ⁻¹ x.1, apply_mem_of_support_subset hsupp_inv x.2⟩
        left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
        right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.1) }
    refine ⟨eqv.permCongr σ_sub, Equiv.Perm.ext fun x ↦ ?_⟩
    by_cases hxt : x ∈ t
    · obtain ⟨i, rfl⟩ := (mem_range_finsetSupportEmbedding ht x).mpr hxt
      rw [Equiv.Perm.embedOfEmbedding_apply_image]
      dsimp [emb, finsetSupportEmbedding, eqv, σ_sub]; rw [Equiv.symm_apply_apply]
    · rw [Equiv.Perm.embedOfEmbedding_apply_of_notMem emb _
        (mt (mem_range_finsetSupportEmbedding ht x).mp hxt)]
      exact (Equiv.Perm.notMem_support.mp fun hm ↦ hxt (hsupp hm)).symm

private theorem image_embedOfEmbedding_derangements_eq_filter_support_eq {n m : ℕ}
    (t : Finset (Fin n)) (ht : t.card = m) :
    (derangements (Fin m)).toFinset.image
        (Equiv.Perm.embedOfEmbedding (finsetSupportEmbedding t ht)) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.support = t) := by
  classical
  let emb := finsetSupportEmbedding t ht
  ext σ
  simp only [Finset.mem_image, Set.mem_toFinset, Equiv.Perm.mem_derangements,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun hsupp ↦ ?_⟩
  · rintro ⟨τ, hτ, rfl⟩; ext x; rw [Equiv.Perm.mem_support]
    by_cases hxt : x ∈ t
    · simp only [hxt, iff_true]
      obtain ⟨i, rfl⟩ := (mem_range_finsetSupportEmbedding ht x).mpr hxt
      rw [Equiv.Perm.embedOfEmbedding_apply_image]; exact fun heq ↦ hτ i (emb.injective heq)
    · simp only [hxt, iff_false, not_not]
      exact Equiv.Perm.embedOfEmbedding_apply_of_notMem emb τ
        (mt (mem_range_finsetSupportEmbedding ht x).mp hxt)
  · have hmem : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).image
        (Equiv.Perm.embedOfEmbedding emb) := by
      rw [image_embedOfEmbedding_univ_eq_filter_support_subset t ht]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hsupp.le⟩
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hmem
    refine ⟨τ, fun i hi ↦ ?_, rfl⟩
    have him : emb i ∈ (Equiv.Perm.embedOfEmbedding emb τ).support :=
      hsupp ▸ (mem_range_finsetSupportEmbedding ht (emb i)).mp ⟨i, rfl⟩
    exact (Equiv.Perm.mem_support.mp him)
      (by rw [Equiv.Perm.embedOfEmbedding_apply_image, hi])

private theorem sum_powerset_neg_one_pow_card_sub {α : Type*} [DecidableEq α] (U : Finset α) :
    ∑ D ∈ U.powerset, (-1 : ℤ) ^ (U.card - D.card) = if U = ∅ then 1 else 0 := by
  induction U using Finset.induction with
  | empty => simp
  | @insert a s has _ =>
    rw [ite_eq_right (Finset.insert_ne_empty (a := a) (s := s)), Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun D hD₁ hD₂ ↦ by
        obtain ⟨E, _, rfl⟩ := Finset.mem_image.mp hD₂
        exact has (Finset.mem_powerset.mp hD₁ (Finset.mem_insert_self a E))),
      Finset.sum_image (fun E₁ hE₁ E₂ hE₂ heq ↦ by
        rw [← Finset.erase_insert (fun h ↦ has (Finset.mem_powerset.mp hE₁ h)), heq,
          Finset.erase_insert (fun h ↦ has (Finset.mem_powerset.mp hE₂ h))]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun D hD ↦ ?_
    have hDsub := Finset.mem_powerset.mp hD
    have haD : a ∉ D := fun h ↦ has (hDsub h)
    have hcardD := Finset.card_le_card hDsub
    rw [Finset.card_insert_of_notMem has, Finset.card_insert_of_notMem haD,
      Nat.succ_sub_succ_eq_sub, show s.card + 1 - D.card = (s.card - D.card) + 1 by omega,
      pow_succ, mul_neg_one, neg_add_cancel]

private theorem sum_powerset_univ_ite_subset {n : ℕ} (S : Finset (Fin n)) :
    ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
      (if S ⊆ B then (-1 : ℤ) ^ (n - B.card) else 0) =
      if S = Finset.univ then 1 else 0 := by
  rw [← Finset.sum_filter]
  have hbij : ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun B ↦ S ⊆ B),
      (-1 : ℤ) ^ (n - B.card) =
      ∑ D ∈ Sᶜ.powerset, (-1 : ℤ) ^ (Sᶜ.card - D.card) := by
    refine (Finset.sum_bij (fun D _ ↦ S ∪ D) (fun _ _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.subset_union_left⟩)
      (fun D₁ hD₁ D₂ hD₂ heq ↦ ?_) (fun B hB ↦ ?_) (fun D hD ↦ ?_)).symm
    · rw [← Finset.union_sdiff_cancel_left
        (disjoint_compl_right.mono_right (Finset.mem_powerset.mp hD₁)), heq,
        Finset.union_sdiff_cancel_left
        (disjoint_compl_right.mono_right (Finset.mem_powerset.mp hD₂))]
    · exact ⟨B \ S, Finset.mem_powerset.mpr fun _ hx ↦ Finset.mem_compl.mpr
        (Finset.mem_sdiff.mp hx).2, Finset.union_sdiff_of_subset (Finset.mem_filter.mp hB).2⟩
    · have htot : S.card + Sᶜ.card = n := by
        have hc := Finset.card_add_card_compl S; rwa [Fintype.card_fin] at hc
      rw [Finset.card_union_of_disjoint
        (disjoint_compl_right.mono_right (Finset.mem_powerset.mp hD))]
      congr 1; omega
  rw [hbij, sum_powerset_neg_one_pow_card_sub]
  exact if_congr (Finset.compl_eq_empty_iff (s := S)) rfl rfl

/-- **Specht character sum over derangements**: for any $\lambda \vdash n$, inclusion--exclusion
over subsets of $\mathrm{Fin}\, n$ yields
$$\sum_{\sigma \in D_n} \chi^\lambda(\sigma) =
  \sum_{k = 0}^n (-1)^{n - k} \binom{n}{k} k! \, f^{\lambda / (k)}.$$ -/
theorem sum_derangements_spechtChar {n : ℕ} (lam : n.Partition) :
    ∑ σ ∈ (derangements (Fin n)).toFinset, spechtChar lam σ =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * ((n.choose k * k ! : ℕ) : ℤ) *
          (Fintype.card (SkewStandardYoungTableau
            (YoungDiagram.horizontal k) (YoungDiagram.ofPartition lam)) : ℤ) := by
  classical
  have hder : ∑ σ ∈ (derangements (Fin n)).toFinset, spechtChar lam σ =
      ∑ σ : Equiv.Perm (Fin n),
        (if σ.support = Finset.univ then (1 : ℤ) else 0) * spechtChar lam σ := by
    simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    congr 1; ext σ; simp [Equiv.Perm.mem_derangements_iff_support_eq_univ]
  rw [hder]
  simp_rw [← sum_powerset_univ_ite_subset, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl
    fun B (_ : B ∈ (Finset.univ : Finset (Fin n)).powerset) ↦
    show ∑ σ : Equiv.Perm (Fin n),
        (if σ.support ⊆ B then (-1 : ℤ) ^ (n - B.card) else 0) * spechtChar lam σ =
      (-1 : ℤ) ^ (n - B.card) * ((B.card ! : ℤ) * (Fintype.card (SkewStandardYoungTableau
        (YoungDiagram.horizontal B.card) (YoungDiagram.ofPartition lam)) : ℤ)) by
      simp_rw [ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum]; congr 1
      rw [← image_embedOfEmbedding_univ_eq_filter_support_subset B rfl,
        Finset.sum_image (fun _ _ _ _ h ↦
          Equiv.Perm.embedOfEmbedding_injective (finsetSupportEmbedding B rfl) h)]
      exact sum_spechtChar_embedOfEmbedding (by simpa using Finset.card_le_univ B) lam _]
  have hmap : Set.MapsTo (fun B : Finset (Fin n) ↦ B.card)
      (Finset.univ : Finset (Fin n)).powerset (Finset.range (n + 1)) := fun B _ ↦
    Finset.mem_range_succ_iff.mpr (by simpa using Finset.card_le_univ B)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfib : (Finset.univ : Finset (Fin n)).powerset.filter (fun B ↦ B.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext B; simp [Finset.mem_powersetCard]
  rw [hfib, Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_powersetCard.mp hB).2],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  push_cast; ring

end DerangementCharacterSum

/-! ### 2. Renteln's Formula and Rencontres Eigenvalue Reduction -/

section RentelnAndRencontres

/-- **Renteln's derangement eigenvalue formula**: for any partition
$\lambda \vdash n$, the real normalized Cayley character value of `derangements (Fin n)` on
`TauCeti.spechtModuleℂ lam` equals
$$\eta_\lambda(0) =
  \sum_{k = 0}^n (-1)^{n - k} \frac{n!}{(n - k)!} \frac{f^{\lambda / (k)}}{f^\lambda}.$$ -/
theorem re_normalCayleyCharVal_derangements_spechtModuleℂ {n : ℕ} (lam : n.Partition) :
    (normalCayleyCharVal (derangements (Fin n)) (spechtModuleℂ lam).ρ).re =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - k) * ((n ! : ℝ) / ((n - k)! : ℝ)) *
          ((Fintype.card (SkewStandardYoungTableau
            (YoungDiagram.horizontal k) (YoungDiagram.ofPartition lam)) : ℝ) /
            (standardCount (YoungDiagram.ofPartition lam) : ℝ)) := by
  have hfinset : @Finset.filter (Equiv.Perm (Fin n)) (· ∈ derangements (Fin n))
      (fun _ ↦ Classical.propDecidable _) Finset.univ = (derangements (Fin n)).toFinset := by
    ext σ; simp
  have hnum : ∑ g ∈ (derangements (Fin n)).toFinset,
      Representation.character (spechtModuleℂ lam).ρ g =
      (((∑ g ∈ (derangements (Fin n)).toFinset, spechtChar lam g : ℤ) : ℝ) : ℂ) := by
    rw [Int.cast_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [FDRep.character_ρ, character_spechtModuleℂ_intCast, Complex.ofReal_intCast]
  have hden : (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) =
      ((standardCount (YoungDiagram.ofPartition lam) : ℝ) : ℂ) := by
    rw [finrank_spechtModuleℂ, finrank_spechtModule, Complex.ofReal_natCast]
  rw [normalCayleyCharVal_eq_sum_div_finrank]; dsimp only
  rw [hfinset, hnum, hden, ← Complex.ofReal_div, Complex.ofReal_re,
    sum_derangements_spechtChar, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hfac_ne : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hchoose : ((n.choose k * k ! : ℕ) : ℝ) = (n ! : ℝ) / ((n - k)! : ℝ) := by
    rw [eq_div_iff hfac_ne]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkle
  push_cast
  rw [← Nat.cast_mul (n.choose k) (k !), hchoose]
  ring

/-- **Renteln's formula for $\eta_\lambda(0)$**: for every
partition $\lambda \vdash n$,
$$\eta_\lambda(0) =
  \sum_{k = 0}^n (-1)^{n - k} \frac{n!}{(n - k)!} \frac{f^{\lambda / (k)}}{f^\lambda}.$$ -/
theorem pointFixingEigenval_zero_eq_renteln {n : ℕ} (lam : n.Partition) :
    pointFixingEigenval lam 0 =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - k) * ((n ! : ℝ) / ((n - k)! : ℝ)) *
          ((Fintype.card (SkewStandardYoungTableau
            (YoungDiagram.horizontal k) (YoungDiagram.ofPartition lam)) : ℝ) /
            (standardCount (YoungDiagram.ofPartition lam) : ℝ)) := by
  rw [pointFixingEigenval_zero_eq_normalCayleyCharVal_derangements,
    re_normalCayleyCharVal_derangements_spechtModuleℂ]

/-- **Rencontres character reduction**: for $k \le n$, $\lambda \vdash n$,
and any injection $e : \mathrm{Fin}\, (n - k) \hookrightarrow \mathrm{Fin}\, n$, summing
$\chi^\lambda$ over all permutations in $S_n$ with exactly $k$ fixed points reduces to
$$\sum_{\sigma \in S(n, k)} \chi^\lambda(\sigma) =
  \binom{n}{k} \sum_{\tau \in D_{n - k}} \chi^\lambda(e_*(\tau)).$$ -/
theorem sum_rencontres_spechtChar_eq_choose_mul {n k : ℕ} (hk : k ≤ n) (lam : n.Partition)
    (e : Fin (n - k) ↪ Fin n) :
    ∑ σ ∈ Equiv.Perm.rencontres (Fin n) k, spechtChar lam σ =
      (n.choose k : ℤ) *
        ∑ τ ∈ (derangements (Fin (n - k))).toFinset,
          spechtChar lam (Equiv.Perm.embedOfEmbedding e τ) := by
  classical
  have hrenc : Equiv.Perm.rencontres (Fin n) k =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.support.card = n - k) := by
    ext σ
    simp only [Equiv.Perm.mem_rencontres_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum := Equiv.Perm.fixedPointCount_add_card_support σ
    rw [Fintype.card_fin] at hsum; omega
  rw [hrenc]
  have hmap : Set.MapsTo (fun σ : Equiv.Perm (Fin n) ↦ σ.support)
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.support.card = n - k))
      (Finset.powersetCard (n - k) (Finset.univ : Finset (Fin n))) := fun σ hσ ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hσ).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hfib : ∀ t ∈ Finset.powersetCard (n - k) (Finset.univ : Finset (Fin n)),
      ∑ σ ∈ (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.support.card = n - k)).filter
          (fun σ ↦ σ.support = t), spechtChar lam σ =
      ∑ τ ∈ (derangements (Fin (n - k))).toFinset,
        spechtChar lam (Equiv.Perm.embedOfEmbedding e τ) := fun t ht ↦ by
    have htc : t.card = n - k := (Finset.mem_powersetCard.mp ht).2
    have hfil : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.support.card = n - k)).filter
        (fun σ ↦ σ.support = t) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.support = t) := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro h; rw [h, htc]
    rw [hfil, ← image_embedOfEmbedding_derangements_eq_filter_support_eq t htc,
      Finset.sum_image (fun _ _ _ _ h ↦
        Equiv.Perm.embedOfEmbedding_injective (finsetSupportEmbedding t htc) h)]
    obtain ⟨γ, hγ⟩ := Equiv.Perm.exists_conj_embedOfEmbedding e (finsetSupportEmbedding t htc)
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [hγ τ, spechtChar_conj]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, Nat.choose_symm hk, nsmul_eq_mul]

/-- **Branching reduction of $\eta_\lambda(k)$ to derangement eigenvalues $\eta_\mu(0)$**:
for $k \le n$ and $\lambda \vdash n$,
$$\eta_\lambda(k) = \frac{\binom{n}{k}}{f^\lambda}
  \sum_{\substack{\mu \vdash n - k \\ \mu \subseteq \lambda}} f^\mu \, f^{\lambda / \mu} \,
  \eta_\mu(0).$$ -/
theorem pointFixingEigenval_eq_choose_mul_sum_skew {n k : ℕ} (hk : k ≤ n) (lam : n.Partition) :
    pointFixingEigenval lam k =
      ((n.choose k : ℝ) / (standardCount (YoungDiagram.ofPartition lam) : ℝ)) *
        ∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
            YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
          (standardCount (YoungDiagram.ofPartition μ) : ℝ) *
            (Fintype.card (SkewStandardYoungTableau
              (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam)) : ℝ) *
            pointFixingEigenval μ 0 := by
  classical
  let e : Fin (n - k) ↪ Fin n := ⟨Fin.castLE (Nat.sub_le n k), Fin.castLE_injective _⟩
  have hsum : (∑ σ ∈ Equiv.Perm.rencontres (Fin n) k, (spechtChar lam σ : ℝ)) =
      (n.choose k : ℝ) *
        ∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
            YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
          (standardCount (YoungDiagram.ofPartition μ) : ℝ) *
            (Fintype.card (SkewStandardYoungTableau
              (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam)) : ℝ) *
            pointFixingEigenval μ 0 := by
    rw [← Int.cast_sum, sum_rencontres_spechtChar_eq_choose_mul hk lam e, Int.cast_mul,
      Int.cast_natCast]
    congr 1
    simp_rw [spechtChar_embedOfEmbedding_eq_sum_filter (Nat.sub_le n k) lam e]
    rw [Finset.sum_comm, Int.cast_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp_rw [← Finset.mul_sum, Int.cast_mul, Int.cast_natCast]
    have hμ0 : (∑ τ ∈ (derangements (Fin (n - k))).toFinset, (spechtChar μ τ : ℝ)) =
        (standardCount (YoungDiagram.ofPartition μ) : ℝ) * pointFixingEigenval μ 0 := by
      have hfpos : (standardCount (YoungDiagram.ofPartition μ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by
          rw [← finrank_spechtModule μ]
          exact (finrank_spechtModule_pos (R := ℚ) μ).ne')
      have hrenc0 : Equiv.Perm.rencontres (Fin (n - k)) 0 =
          (derangements (Fin (n - k))).toFinset := by
        ext τ
        rw [← Finset.mem_coe, coe_rencontres_zero, Set.mem_toFinset]
      rw [pointFixingEigenval_eq_sum_spechtChar_div_standardCount μ 0, hrenc0,
        mul_div_cancel₀ _ hfpos]
    rw [Int.cast_sum, hμ0]
    ring
  rw [pointFixingEigenval_eq_sum_spechtChar_div_standardCount, hsum, div_mul_eq_mul_div,
    mul_div_assoc]

end RentelnAndRencontres

end Papers.arxiv_2302_00929
