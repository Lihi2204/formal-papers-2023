module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Filipów, Adam Kwela, "Spaces not
   distinguishing ideal pointwise and $\sigma$-uniform convergence", arXiv:2308.09557 (v1),
   https://arxiv.org/abs/2308.09557. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09557.CardinalBounds
public import Papers.arxiv_2308_09557.VojtasRelations

import Mathlib.Data.Nat.Pairing

/-!
# Section 5.2 of `arXiv:2308.09557v1`: Fubini Products and Combinatorial Cardinals

This module formalizes Section 5.2 (`paper.tex:1558-1699`) and the $\{\emptyset\} \otimes
\mathrm{Fin}$ computations needed in Section 5.3 (`paper.tex:1727, 1752-1756`) of Rafał Filipów
and Adam Kwela, *Spaces not distinguishing ideal pointwise and $\sigma$-uniform convergence*
(`arXiv:2308.09557v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Bijective pushforward invariance (`Order.Ideal.mapEquiv`) and Galois--Tukey bounds**:
   invariance of `hatPI`, `partI`, `monoI`, `bSubS`, `bSubSOne`, `bSigma`, `bSigmaOne`, `addOmega`,
   `addOmegaOne`, `cSet`, `cSetSeq`, `dSet`, and `vojtasB` under equivalences, plus
   `isFree_fubiniProd_of_isFree_of_isProper`.
2. **Lemma 5.8** (`lem_bSigmaOne_fubiniProd_le_left`, `lem_addOmegaOne_fubiniProd_le_left`,
   `lem_bnumbers_fubiniProd_left`): $\mathfrak{b}_\sigma(\mathcal{I} \otimes \mathcal{J}) \le
   \mathfrak{b}_\sigma(\mathcal{I})$ and $\mathrm{add}_\omega(\mathcal{I} \otimes \mathcal{J})
   \le \mathrm{add}_\omega(\mathcal{I})$.
3. **Lemma 5.9** (`lem_bSigmaOne_fubiniProd_le_right`, `lem_addOmegaOne_fubiniProd_le_right`,
   `lem_bnumbers_fubiniProd_right`): $\mathfrak{b}_\sigma(\mathcal{I} \otimes \mathcal{J}) \le
   \mathfrak{b}_\sigma(\mathcal{J})$ and $\mathrm{add}_\omega(\mathcal{I} \otimes \mathcal{J})
   \le \mathrm{add}_\omega(\mathcal{J})$.
4. **Lemma 5.10** (`lem_min_bSigmaOne_le_bSigmaOne_fubiniProd`):
   $\min\{\mathfrak{b}_\sigma(\mathcal{I}), \mathfrak{b}_\sigma(\mathcal{J})\} \le
   \mathfrak{b}_\sigma(\mathcal{I} \otimes \mathcal{J})$.
5. **Theorem 5.11** (`thm_bSubSOne_fubiniProd`, `thm_bSigmaOne_fubiniProd`,
   `thm_addOmegaOne_fubiniProd`, `thm_bnumbers_fubiniProd`): $\mathfrak{b}_s(\mathcal{I} \otimes
   \mathcal{J}) = \mathfrak{b}_s(\mathcal{I})$ (proved directly under standard Lean axioms via
   Galois--Tukey maps on $\mathcal{D}_{\mathcal{I} \otimes \mathcal{J}}$ and
   $\mathcal{D}_{\mathcal{I}}$),
   $\mathfrak{b}_\sigma(\mathcal{I} \otimes \mathcal{J}) = \min\{\mathfrak{b}_\sigma(\mathcal{I}),
   \mathfrak{b}_\sigma(\mathcal{J})\}$, and $\mathrm{add}_\omega(\mathcal{I} \otimes \mathcal{J})
   \le \min\{\mathrm{add}_\omega(\mathcal{I}), \mathrm{add}_\omega(\mathcal{J})\}$.
6. **Example 5.12** (`exm_addOmegaOne_finite_fubiniProd_finite`):
   $\mathrm{add}_\omega(\mathrm{Fin} \otimes \mathrm{Fin}) = \mathfrak{b}$ while
   $\mathrm{add}_\omega(\mathrm{Fin}) = \infty$.
7. **Section 5.3 $\{\emptyset\} \otimes \mathrm{Fin}$ identities**:
   `addStar_bot_fubiniProd_finite_eq_boundingNumber` and
   `bSubSOne_bot_fubiniProd_finite_eq_boundingNumber`.

## Source correspondence

`paper.tex` (`arXiv:2308.09557v1`):
- Lemma 5.8 (`\label{lem:bnumbers-for-Fubini-products-for-left-ideal}`,
  `paper.tex:1561-1580`).
- Lemma 5.9 (`\label{lem:bnumbers-for-Fubini-products-for-right-ideal}`,
  `paper.tex:1582-1605`).
- Lemma 5.10 (`\label{lem:bnumbers-for-Fubini-products-for-left-right-ideal}`,
  `paper.tex:1607-1645`).
- Theorem 5.11 (`\label{thm:bnumbers-for-Fubini-products}`, `paper.tex:1648-1666`).
- Example 5.12 (`\label{exm:add-omega-for-FINxFIN}`, `paper.tex:1671-1698`).
- Theorem 5.13(6) prerequisites (`paper.tex:1727, 1752-1756`).
-/

public section

universe u v

namespace Papers.arxiv_2308_09557

open Filter Function Order PaperLib Set
open scoped Cardinal

/-! ### 1. Internal `WithTop Cardinal` and Ideal-Union Helpers -/

section Helpers

private lemma coe_sInf_eq_sInf_image {S₀ : Set Cardinal.{u}} (hne : S₀.Nonempty) :
    ((sInf S₀ : Cardinal.{u}) : WithTop Cardinal.{u}) =
      sInf ((fun c : Cardinal.{u} ↦ (c : WithTop Cardinal.{u})) '' S₀) :=
  le_antisymm
    (le_sInf fun _ ⟨_, hc, h⟩ ↦ h ▸ WithTop.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow S₀) hc))
    (sInf_le ⟨sInf S₀, csInf_mem hne, rfl⟩)

private lemma coe_lt_sInf_card_iff {Y : Type u} {Q : Set Y → Prop} {κ : Cardinal.{u}} :
    (κ : WithTop Cardinal.{u}) <
        sInf {(#𝒜 : WithTop Cardinal.{u}) | (𝒜 : Set Y) (_ : Q 𝒜)} ↔
      ∀ 𝒜 : Set Y, #𝒜 ≤ κ → ¬ Q 𝒜 := by
  let S₀ : Set Cardinal.{u} := {#𝒜 | (𝒜 : Set Y) (_ : Q 𝒜)}
  have himg : {(#𝒜 : WithTop Cardinal.{u}) | (𝒜 : Set Y) (_ : Q 𝒜)} =
      (fun c : Cardinal.{u} ↦ (c : WithTop Cardinal.{u})) '' S₀ := by ext x; simp [S₀]
  rw [himg]
  refine ⟨fun hlt 𝒜 hle hQ ↦ ?_, fun H ↦ ?_⟩
  · have hmem : (#𝒜 : WithTop Cardinal.{u}) ∈
        (fun c : Cardinal.{u} ↦ (c : WithTop Cardinal.{u})) '' S₀ := ⟨#𝒜, ⟨𝒜, hQ, rfl⟩, rfl⟩
    exact not_le_of_gt hlt ((sInf_le hmem).trans (WithTop.coe_le_coe.mpr hle))
  · rcases S₀.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Set.image_empty, sInf_empty]; exact WithTop.coe_lt_top κ
    · rw [← coe_sInf_eq_sInf_image hne, WithTop.coe_lt_coe]
      obtain ⟨𝒜, hQ, hcard⟩ := csInf_mem hne; by_contra! hle; exact H 𝒜 (hcard.trans_le hle) hQ

private lemma withTop_card_le_of_forall_coe_lt {x y : WithTop Cardinal.{u}}
    (h : ∀ κ : Cardinal.{u}, (κ : WithTop Cardinal.{u}) < x → (κ : WithTop Cardinal.{u}) < y) :
    x ≤ y := by
  cases y with
  | top => exact le_top
  | coe b => by_contra! hlt; exact lt_irrefl _ (h b hlt)

private lemma iUnion_le_zero {ι : Type u} (E : ℕ → Set ι) : (⋃ i ≤ 0, E i) = E 0 := by
  ext x; simp only [mem_iUnion, Nat.le_zero, exists_prop, exists_eq_left]

private lemma iUnion_le_succ {ι : Type u} (E : ℕ → Set ι) (k : ℕ) :
    (⋃ i ≤ k + 1, E i) = (⋃ i ≤ k, E i) ∪ E (k + 1) := by
  ext x; simp only [mem_iUnion, mem_union, exists_prop]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, hx⟩
    exact (Nat.lt_or_eq_of_le hi).elim (fun hlt ↦ Or.inl ⟨i, Nat.lt_succ_iff.mp hlt, hx⟩)
      (fun h ↦ Or.inr (h ▸ hx))
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, Nat.le_succ_of_le hi, hx⟩
    · exact ⟨k + 1, le_rfl, hx⟩

private lemma ideal_iUnion_le_mem {ι : Type u} (I : Order.Ideal (Set ι)) {E : ℕ → Set ι}
    (hE : ∀ i : ℕ, E i ∈ I) (n : ℕ) : (⋃ i ≤ n, E i) ∈ I := by
  induction n with
  | zero => rw [iUnion_le_zero]; exact hE 0
  | succ k ih => rw [iUnion_le_succ]; exact I.sup_mem ih (hE (k + 1))

private lemma ideal_iUnion_le_mem' {ι : Type u} (I : Order.Ideal (Set ι)) {E : ℕ → Set ι}
    (n : ℕ) (hE : ∀ i ≤ n, E i ∈ I) : (⋃ i ≤ n, E i) ∈ I := by
  induction n with
  | zero => rw [iUnion_le_zero]; exact hE 0 le_rfl
  | succ k ih =>
    rw [iUnion_le_succ]
    exact I.sup_mem (ih fun i hi ↦ hE i (Nat.le_succ_of_le hi)) (hE (k + 1) le_rfl)

private lemma mem_iUnion_slice_notMem_of_sublevel_notMem {J : Order.Ideal (Set ℕ)}
    {y : ℕ × ℕ → ℕ} {n k : ℕ} (hnot : {m : ℕ | y (n, m) ≤ k} ∉ J) :
    n ∈ ⋃ j ≤ k, {n : ℕ | Prod.mk n ⁻¹' (y ⁻¹' {j}) ∉ J} := by
  by_contra hnone
  refine hnot (J.lower (fun m hm ↦ ?_)
    (ideal_iUnion_le_mem' J (E := fun j ↦ Prod.mk n ⁻¹' (y ⁻¹' {j})) k fun j hj ↦ ?_))
  · exact mem_iUnion₂.mpr ⟨y (n, m), hm, rfl⟩
  · by_contra hjnot
    exact hnone (mem_iUnion₂.mpr ⟨j, hj, hjnot⟩)

end Helpers

/-! ### 2. Bijective Pushforward Invariance (`Order.Ideal.mapEquiv`) and Galois--Tukey Maps -/

section MapEquivInvariance

/-- Pushforward invariance of `hatPI` under `Order.Ideal.mapEquiv`. -/
theorem hatPI_mapEquiv {α β : Type u} (e : α ≃ β) (I : Order.Ideal (Set α)) (E : ℕ → Set β) :
    E ∈ hatPI (I.mapEquiv e) ↔ (fun k ↦ e ⁻¹' E k) ∈ hatPI I := by
  simp only [mem_hatPI_iff, Order.Ideal.mem_mapEquiv_iff]
  refine and_congr_right' ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · rw [Function.onFun, Set.disjoint_left]
    intro a hai haj
    exact Set.disjoint_left.mp (h hij) hai haj
  · rw [Function.onFun, Set.disjoint_left]
    intro b hbi hbj
    exact Set.disjoint_left.mp (h hij)
      (show e.symm b ∈ e ⁻¹' E i by simpa using hbi)
      (show e.symm b ∈ e ⁻¹' E j by simpa using hbj)

/-- Pushforward invariance of `partI` under `Order.Ideal.mapEquiv`. -/
theorem partI_mapEquiv {α β : Type u} (e : α ≃ β) (I : Order.Ideal (Set α)) (A : ℕ → Set β) :
    A ∈ partI (I.mapEquiv e) ↔ (fun k ↦ e ⁻¹' A k) ∈ partI I := by
  simp only [mem_partI_iff, hatPI_mapEquiv]
  refine and_congr_right' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← preimage_iUnion, h, preimage_univ]
  · ext b
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := mem_iUnion.mp (h ▸ mem_univ (e.symm b))
    exact ⟨k, by simpa using hk⟩

/-- Pushforward invariance of `monoI` under `Order.Ideal.mapEquiv`. -/
theorem monoI_mapEquiv {α β : Type u} (e : α ≃ β) (I : Order.Ideal (Set α)) (E : ℕ → Set β) :
    E ∈ monoI (I.mapEquiv e) ↔ (fun k ↦ e ⁻¹' E k) ∈ monoI I := by
  simp only [mem_monoI_iff, Order.Ideal.mem_mapEquiv_iff]
  refine and_congr_right' ⟨fun h k a ha ↦ h k ha, fun h k b hb ↦ ?_⟩
  simpa using h k (show e.symm b ∈ e ⁻¹' E k by simpa using hb)

private lemma bSubS_mapEquiv_le {α β : Type u} (e : α ≃ β) (I J K : Order.Ideal (Set α)) :
    bSubS (I.mapEquiv e) (J.mapEquiv e) (K.mapEquiv e) ≤ bSubS I J K := by
  rw [bSubS_def, bSubS_def]
  refine le_sInf ?_
  rintro _ ⟨ℰ, ⟨hℰsub, hℰcov⟩, rfl⟩
  let φ : (ℕ → Set α) → (ℕ → Set β) := fun E k ↦ e '' E k
  refine (sInf_le (a := (#(φ '' ℰ) : WithTop Cardinal.{u})) ?_).trans
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
  refine ⟨φ '' ℰ, ⟨?_, fun A hA ↦ ?_⟩, rfl⟩
  · rintro _ ⟨E, hE, rfl⟩
    rw [hatPI_mapEquiv]
    have hpre : (fun k ↦ e ⁻¹' φ E k) = E := funext fun k ↦ e.preimage_image (E k)
    rw [hpre]
    exact hℰsub hE
  · obtain ⟨E, hE, hnot⟩ := hℰcov (fun k ↦ e ⁻¹' A k) ((partI_mapEquiv e J A).mp hA)
    refine ⟨φ E, ⟨E, hE, rfl⟩, fun hmem ↦ hnot ?_⟩
    rw [Order.Ideal.mem_mapEquiv_iff] at hmem
    have hpre : e ⁻¹' (⋃ n : ℕ, A (n + 1) ∩ ⋃ k ≤ n, φ E k) =
        ⋃ n : ℕ, e ⁻¹' A (n + 1) ∩ ⋃ k ≤ n, E k := by
      ext a
      simp [φ]
    exact hpre ▸ hmem

/-- Pushforward invariance of `bSubS` under `Order.Ideal.mapEquiv`. -/
theorem bSubS_mapEquiv {α β : Type u} (e : α ≃ β) (I J K : Order.Ideal (Set α)) :
    bSubS (I.mapEquiv e) (J.mapEquiv e) (K.mapEquiv e) = bSubS I J K := by
  refine le_antisymm (bSubS_mapEquiv_le e I J K) ?_
  have h := bSubS_mapEquiv_le e.symm (I.mapEquiv e) (J.mapEquiv e) (K.mapEquiv e)
  rwa [Order.Ideal.mapEquiv_symm_apply, Order.Ideal.mapEquiv_symm_apply,
    Order.Ideal.mapEquiv_symm_apply] at h

/-- Pushforward invariance of `bSubSOne` under `Order.Ideal.mapEquiv`. -/
theorem bSubSOne_mapEquiv {α β : Type u} (e : α ≃ β) (I : Order.Ideal (Set α)) :
    bSubSOne (I.mapEquiv e) = bSubSOne I := by
  simp only [bSubSOne_def, bSubS_mapEquiv]

private lemma bSigma_mapEquiv_le {α β : Type u} (e : α ≃ β) (I J : Order.Ideal (Set α)) :
    bSigma (I.mapEquiv e) (J.mapEquiv e) ≤ bSigma I J := by
  rw [bSigma_def, bSigma_def]
  refine le_sInf ?_
  rintro _ ⟨ℰ, ⟨hℰsub, hℰcov⟩, rfl⟩
  let φ : (ℕ → Set α) → (ℕ → Set β) := fun E k ↦ e '' E k
  refine (sInf_le (a := (#(φ '' ℰ) : WithTop Cardinal.{u})) ?_).trans
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
  refine ⟨φ '' ℰ, ⟨?_, fun A hA ↦ ?_⟩, rfl⟩
  · rintro _ ⟨E, hE, rfl⟩
    rw [monoI_mapEquiv]
    have hpre : (fun k ↦ e ⁻¹' φ E k) = E := funext fun k ↦ e.preimage_image (E k)
    rw [hpre]
    exact hℰsub hE
  · obtain ⟨E, hE, hinf⟩ := hℰcov (fun k ↦ e ⁻¹' A k) ((monoI_mapEquiv e J A).mp hA)
    refine ⟨φ E, ⟨E, hE, rfl⟩, ?_⟩
    have heq : {n : ℕ | ¬ φ E n ⊆ A n} = {n : ℕ | ¬ E n ⊆ e ⁻¹' A n} := by
      ext n
      simp only [mem_ofPred_eq, φ, Set.image_subset_iff]
    exact heq ▸ hinf

/-- Pushforward invariance of `bSigma` under `Order.Ideal.mapEquiv`. -/
theorem bSigma_mapEquiv {α β : Type u} (e : α ≃ β) (I J : Order.Ideal (Set α)) :
    bSigma (I.mapEquiv e) (J.mapEquiv e) = bSigma I J := by
  refine le_antisymm (bSigma_mapEquiv_le e I J) ?_
  have h := bSigma_mapEquiv_le e.symm (I.mapEquiv e) (J.mapEquiv e)
  rwa [Order.Ideal.mapEquiv_symm_apply, Order.Ideal.mapEquiv_symm_apply] at h

/-- Pushforward invariance of `bSigmaOne` under `Order.Ideal.mapEquiv`. -/
theorem bSigmaOne_mapEquiv {α β : Type u} (e : α ≃ β) (I : Order.Ideal (Set α)) :
    bSigmaOne (I.mapEquiv e) = bSigmaOne I := by
  simp only [bSigmaOne_def, bSigma_mapEquiv]

private lemma addOmega_mapEquiv_le {α β : Type u} (e : α ≃ β) (I J : Order.Ideal (Set α)) :
    addOmega (I.mapEquiv e) (J.mapEquiv e) ≤ addOmega I J := by
  rw [addOmega_def, addOmega_def]
  refine le_sInf ?_
  rintro _ ⟨𝒜, ⟨h𝒜sub, h𝒜cov⟩, rfl⟩
  let φ : Set α → Set β := fun A ↦ e '' A
  refine (sInf_le (a := (#(φ '' 𝒜) : WithTop Cardinal.{u})) ?_).trans
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
  refine ⟨φ '' 𝒜, ⟨?_, fun B hB ↦ ?_⟩, rfl⟩
  · rintro _ ⟨A, hA, rfl⟩
    change e '' A ∈ I.mapEquiv e
    rw [Order.Ideal.mem_mapEquiv_iff, e.preimage_image]
    exact h𝒜sub hA
  · obtain ⟨A, hA, hnot⟩ := h𝒜cov (fun n ↦ e ⁻¹' B n)
      fun n ↦ Order.Ideal.mem_mapEquiv_iff.mp (hB n)
    refine ⟨φ A, ⟨A, hA, rfl⟩, fun n hsub ↦ hnot n ?_⟩
    exact Set.image_subset_iff.mp hsub

/-- Pushforward invariance of `addOmega` under `Order.Ideal.mapEquiv`. -/
theorem addOmega_mapEquiv {α β : Type u} (e : α ≃ β) (I J : Order.Ideal (Set α)) :
    addOmega (I.mapEquiv e) (J.mapEquiv e) = addOmega I J := by
  refine le_antisymm (addOmega_mapEquiv_le e I J) ?_
  have h := addOmega_mapEquiv_le e.symm (I.mapEquiv e) (J.mapEquiv e)
  rwa [Order.Ideal.mapEquiv_symm_apply, Order.Ideal.mapEquiv_symm_apply] at h

/-- Pushforward invariance of `addOmegaOne` under `Order.Ideal.mapEquiv`. -/
theorem addOmegaOne_mapEquiv {α β : Type u} (e : α ≃ β) (I : Order.Ideal (Set α)) :
    addOmegaOne (I.mapEquiv e) = addOmegaOne I := by
  simp only [addOmegaOne_def, addOmega_mapEquiv]

/-- Pushforward invariance of `cSet` under `Order.Ideal.mapEquiv`. -/
theorem cSet_mapEquiv {α β : Type u} (e : α ≃ β) (I : Order.Ideal (Set α)) (x : β → Bool) :
    x ∈ cSet (I.mapEquiv e) ↔ x ∘ e ∈ cSet I := by
  rw [mem_cSet_iff, Order.Ideal.mem_mapEquiv_iff, mem_cSet_iff]
  rfl

/-- Pushforward invariance of `cSetSeq` under `Order.Ideal.mapEquiv`. -/
theorem cSetSeq_mapEquiv {α β : Type u} (e : α ≃ β) (I : Order.Ideal (Set α))
    (y : ℕ → β → Bool) : y ∈ cSetSeq (I.mapEquiv e) ↔ (fun k ↦ y k ∘ e) ∈ cSetSeq I := by
  simp only [mem_cSetSeq_iff, cSet_mapEquiv]

/-- Pushforward invariance of `dSet` under `Order.Ideal.mapEquiv`. -/
theorem dSet_mapEquiv {α β : Type u} (e : α ≃ β) (I : Order.Ideal (Set α)) (x : β → ℕ) :
    x ∈ dSet (I.mapEquiv e) ↔ x ∘ e ∈ dSet I := by
  simp only [mem_dSet_iff, Order.Ideal.mem_mapEquiv_iff, Set.preimage_comp]

/-- General Galois--Tukey upper bound for `vojtasB`: a morphism `(φ, ψ)` from `R₂` to `R₁`
satisfying `R₁.rel (φ x) y → R₂.rel x (ψ y)` yields `vojtasB R₁ ≤ vojtasB R₂`. -/
theorem vojtasB_le_of_galoisTukey {α₁ β₁ α₂ β₂ : Type u}
    {R₁ : VojtasRel α₁ β₁} {R₂ : VojtasRel α₂ β₂} (φ : α₂ → α₁) (ψ : β₁ → β₂)
    (hdom : ∀ x ∈ R₂.dom, φ x ∈ R₁.dom) (hran : ∀ y ∈ R₁.ran, ψ y ∈ R₂.ran)
    (hrel : ∀ x ∈ R₂.dom, ∀ y ∈ R₁.ran, R₁.rel (φ x) y → R₂.rel x (ψ y)) :
    vojtasB R₁ ≤ vojtasB R₂ := by
  rw [vojtasB_def, vojtasB_def]
  refine le_sInf ?_
  rintro _ ⟨B, hB, rfl⟩
  rw [isVojtasUnbounded_iff] at hB
  refine (sInf_le (a := (#(φ '' B) : WithTop Cardinal.{u})) ?_).trans
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
  refine ⟨φ '' B, isVojtasUnbounded_iff.mpr ⟨?_, fun y hy ↦ ?_⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hdom x (hB.1 hx)
  · obtain ⟨x, hxB, hnot⟩ := hB.2 (ψ y) (hran y hy)
    exact ⟨φ x, ⟨x, hxB, rfl⟩, fun hrel₁ ↦ hnot (hrel x (hB.1 hxB) y hy hrel₁)⟩

/-- Equivariance of `vojtasB` under a pair of domain/codomain bijections. -/
theorem vojtasB_congr_equiv {α₁ β₁ α₂ β₂ : Type u}
    {R₁ : VojtasRel α₁ β₁} {R₂ : VojtasRel α₂ β₂} (eα : α₁ ≃ α₂) (eβ : β₁ ≃ β₂)
    (hdom : ∀ x : α₁, x ∈ R₁.dom ↔ eα x ∈ R₂.dom)
    (hran : ∀ y : β₁, y ∈ R₁.ran ↔ eβ y ∈ R₂.ran)
    (hrel : ∀ (x : α₁) (y : β₁), R₁.rel x y ↔ R₂.rel (eα x) (eβ y)) :
    vojtasB R₁ = vojtasB R₂ := by
  refine le_antisymm ?_ ?_
  · refine vojtasB_le_of_galoisTukey eα.symm eβ
      (fun x hx ↦ (hdom (eα.symm x)).mpr (by simpa using hx))
      (fun y hy ↦ (hran y).mp hy)
      (fun x _ y _ h ↦ ?_)
    have h' := (hrel (eα.symm x) y).mp h
    simpa using h'
  · refine vojtasB_le_of_galoisTukey eα eβ.symm
      (fun x hx ↦ (hdom x).mp hx)
      (fun y hy ↦ (hran (eβ.symm y)).mpr (by simpa using hy))
      (fun x _ y _ h ↦ ?_)
    exact (hrel x (eβ.symm y)).mpr (by simpa using h)

private def precompEquiv {α β : Type u} (e : α ≃ β) (γ : Type v) : (β → γ) ≃ (α → γ) where
  toFun x := x ∘ e
  invFun y := y ∘ e.symm
  left_inv x := funext fun b ↦ congrArg x (e.apply_symm_apply b)
  right_inv y := funext fun a ↦ congrArg y (e.symm_apply_apply a)

private lemma vojtasB_restrict_dSet_mapEquiv {α β : Type u} (e : α ≃ β)
    (J K : Order.Ideal (Set α))
    (R₁ : VojtasRel (α → ℕ) (α → ℕ)) (R₂ : VojtasRel (β → ℕ) (β → ℕ))
    (hR₁d : R₁.dom = Set.univ) (hR₁r : R₁.ran = Set.univ)
    (hR₂d : R₂.dom = Set.univ) (hR₂r : R₂.ran = Set.univ)
    (hrel : ∀ x y : β → ℕ, R₂.rel x y ↔ R₁.rel (x ∘ e) (y ∘ e)) :
    vojtasB (R₂.restrict (dSet (K.mapEquiv e)) (dSet (J.mapEquiv e))) =
      vojtasB (R₁.restrict (dSet K) (dSet J)) :=
  vojtasB_congr_equiv (precompEquiv e ℕ) (precompEquiv e ℕ)
    (fun x ↦ by
      simp only [VojtasRel.restrict_dom, hR₂d, hR₁d, univ_inter]
      exact dSet_mapEquiv e K x)
    (fun y ↦ by
      simp only [VojtasRel.restrict_ran, hR₂r, hR₁r, univ_inter]
      exact dSet_mapEquiv e J y)
    (fun x y ↦ by simp only [VojtasRel.restrict_rel]; exact hrel x y)

/-- Pushforward invariance of `vojtasB` for `(geIdealRel I).restrict (dSet K) (dSet J)`. -/
theorem vojtasB_geIdealRel_mapEquiv {α β : Type u} (e : α ≃ β)
    (I J K : Order.Ideal (Set α)) :
    vojtasB ((geIdealRel (I.mapEquiv e)).restrict (dSet (K.mapEquiv e)) (dSet (J.mapEquiv e))) =
      vojtasB ((geIdealRel I).restrict (dSet K) (dSet J)) :=
  vojtasB_restrict_dSet_mapEquiv e J K (geIdealRel I) (geIdealRel (I.mapEquiv e))
    (geIdealRel_dom I) (geIdealRel_ran I)
    (geIdealRel_dom (I.mapEquiv e)) (geIdealRel_ran (I.mapEquiv e))
    (fun x y ↦ by simp only [geIdealRel_rel, Order.Ideal.mem_mapEquiv_iff]; rfl)

/-- Pushforward invariance of `vojtasB` for `(gtIdealRel I).restrict (dSet K) (dSet J)`. -/
theorem vojtasB_gtIdealRel_mapEquiv {α β : Type u} (e : α ≃ β)
    (I J K : Order.Ideal (Set α)) :
    vojtasB ((gtIdealRel (I.mapEquiv e)).restrict (dSet (K.mapEquiv e)) (dSet (J.mapEquiv e))) =
      vojtasB ((gtIdealRel I).restrict (dSet K) (dSet J)) :=
  vojtasB_restrict_dSet_mapEquiv e J K (gtIdealRel I) (gtIdealRel (I.mapEquiv e))
    (gtIdealRel_dom I) (gtIdealRel_ran I)
    (gtIdealRel_dom (I.mapEquiv e)) (gtIdealRel_ran (I.mapEquiv e))
    (fun x y ↦ by simp only [gtIdealRel_rel, Order.Ideal.mem_mapEquiv_iff]; rfl)

/-- Pushforward invariance of `vojtasB` for `(leIdealRel I).restrict (dSet K) (dSet J)`. -/
theorem vojtasB_leIdealRel_mapEquiv {α β : Type u} (e : α ≃ β)
    (I J K : Order.Ideal (Set α)) :
    vojtasB ((leIdealRel (I.mapEquiv e)).restrict (dSet (K.mapEquiv e)) (dSet (J.mapEquiv e))) =
      vojtasB ((leIdealRel I).restrict (dSet K) (dSet J)) :=
  vojtasB_restrict_dSet_mapEquiv e J K (leIdealRel I) (leIdealRel (I.mapEquiv e))
    (leIdealRel_dom I) (leIdealRel_ran I)
    (leIdealRel_dom (I.mapEquiv e)) (leIdealRel_ran (I.mapEquiv e))
    (fun x y ↦ by simp only [leIdealRel_rel, Order.Ideal.mem_mapEquiv_iff]; rfl)

/-- Pushforward invariance of `vojtasB` for `(ltIdealRel I).restrict (dSet K) (dSet J)`. -/
theorem vojtasB_ltIdealRel_mapEquiv {α β : Type u} (e : α ≃ β)
    (I J K : Order.Ideal (Set α)) :
    vojtasB ((ltIdealRel (I.mapEquiv e)).restrict (dSet (K.mapEquiv e)) (dSet (J.mapEquiv e))) =
      vojtasB ((ltIdealRel I).restrict (dSet K) (dSet J)) :=
  vojtasB_restrict_dSet_mapEquiv e J K (ltIdealRel I) (ltIdealRel (I.mapEquiv e))
    (ltIdealRel_dom I) (ltIdealRel_ran I)
    (ltIdealRel_dom (I.mapEquiv e)) (ltIdealRel_ran (I.mapEquiv e))
    (fun x y ↦ by simp only [ltIdealRel_rel, Order.Ideal.mem_mapEquiv_iff]; rfl)

/-- Pushforward invariance of `vojtasB` for `(succeqRel β).restrict (dSet (I.mapEquiv e))
(dSet (J.mapEquiv e))`. -/
theorem vojtasB_succeqRel_mapEquiv {α β : Type u} (e : α ≃ β)
    (I J : Order.Ideal (Set α)) :
    vojtasB ((succeqRel β).restrict (dSet (I.mapEquiv e)) (dSet (J.mapEquiv e))) =
      vojtasB ((succeqRel α).restrict (dSet I) (dSet J)) := by
  refine vojtasB_restrict_dSet_mapEquiv e J I (succeqRel α) (succeqRel β)
    (succeqRel_dom α) (succeqRel_ran α) (succeqRel_dom β) (succeqRel_ran β) (fun x y ↦ ?_)
  simp only [succeqRel_rel, succeqPred_iff]
  have heq : {m : ℕ | ∃ b : β, x b ≤ m ∧ m < y b} =
      {m : ℕ | ∃ a : α, (x ∘ e) a ≤ m ∧ m < (y ∘ e) a} := by
    ext m
    exact ⟨fun ⟨b, h1, h2⟩ ↦ ⟨e.symm b, by simpa using h1, by simpa using h2⟩,
      fun ⟨a, h1, h2⟩ ↦ ⟨e a, h1, h2⟩⟩
  rw [heq]

/-- Pushforward invariance of `vojtasB` for `(leOmegaRel β).restrict (cSet (I.mapEquiv e))
(cSetSeq (J.mapEquiv e))`. -/
theorem vojtasB_leOmegaRel_mapEquiv {α β : Type u} (e : α ≃ β)
    (I J : Order.Ideal (Set α)) :
    vojtasB ((leOmegaRel β).restrict (cSet (I.mapEquiv e)) (cSetSeq (J.mapEquiv e))) =
      vojtasB ((leOmegaRel α).restrict (cSet I) (cSetSeq J)) := by
  let eSeq : (ℕ → β → Bool) ≃ (ℕ → α → Bool) :=
    { toFun := fun y k ↦ y k ∘ e
      invFun := fun y k ↦ y k ∘ e.symm
      left_inv := fun y ↦ funext fun k ↦ funext fun b ↦
        congrArg (y k) (e.apply_symm_apply b)
      right_inv := fun y ↦ funext fun k ↦ funext fun a ↦
        congrArg (y k) (e.symm_apply_apply a) }
  refine vojtasB_congr_equiv (precompEquiv e Bool) eSeq
    (fun x ↦ by
      simp only [VojtasRel.restrict_dom, leOmegaRel_dom, univ_inter]
      exact cSet_mapEquiv e I x)
    (fun y ↦ by
      simp only [VojtasRel.restrict_ran, leOmegaRel_ran, univ_inter]
      exact cSetSeq_mapEquiv e J y)
    (fun x y ↦ by
      simp only [VojtasRel.restrict_rel, leOmegaRel_rel]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, fun a ↦ hk (e a)⟩,
        fun ⟨k, hk⟩ ↦ ⟨k, fun b ↦ by
          have hb := hk (e.symm b)
          simpa [precompEquiv, eSeq] using hb⟩⟩)

/-- If `I` is a free ideal on `α` and `J` is a proper ideal on `β`, then
`Order.Ideal.fubiniProd I J` is a free ideal on `α × β`. -/
theorem isFree_fubiniProd_of_isFree_of_isProper {α β : Type*}
    {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)} (hI : I.IsFree) (hJ : J.IsProper) :
    (Order.Ideal.fubiniProd I J).IsFree := by
  rw [Order.Ideal.isFree_iff_finite_subset_mem]
  refine ⟨Order.Ideal.isProper_fubiniProd hI.toIsProper hJ, fun F hF ↦ ?_⟩
  rw [Order.Ideal.mem_fubiniProd_iff]
  refine I.lower (fun x hx ↦ ?_) (hI.finite_mem (hF.image Prod.fst))
  by_contra hxnot
  have hem : Prod.mk x ⁻¹' F = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy ↦ hxnot ⟨(x, y), hy, rfl⟩
  exact hx (hem ▸ J.bot_mem)

/-- Horizontal strip lifting into `Order.Ideal.fubiniProd`: `E ∈ I` implies `E ×ˢ Set.univ ∈
Order.Ideal.fubiniProd I J`. -/
theorem prod_univ_left_mem_fubiniProd {α β : Type*}
    {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)} {E : Set α} (hE : E ∈ I) :
    E ×ˢ (Set.univ : Set β) ∈ Order.Ideal.fubiniProd I J := by
  rw [Order.Ideal.mem_fubiniProd_iff]
  refine I.lower (fun x hx ↦ ?_) hE
  by_contra hxE
  have hem : Prod.mk x ⁻¹' (E ×ˢ (Set.univ : Set β)) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hy ↦ hxE hy.1
  exact hx (hem ▸ J.bot_mem)

/-- Vertical strip lifting into `Order.Ideal.fubiniProd`: `E ∈ J` implies `Set.univ ×ˢ E ∈
Order.Ideal.fubiniProd I J`. -/
theorem univ_prod_right_mem_fubiniProd {α β : Type*} (I : Order.Ideal (Set α))
    {J : Order.Ideal (Set β)} {E : Set β} (hE : E ∈ J) :
    (Set.univ : Set α) ×ˢ E ∈ Order.Ideal.fubiniProd I J := by
  rw [Order.Ideal.mem_fubiniProd_iff]
  have hem : {x : α | Prod.mk x ⁻¹' ((Set.univ : Set α) ×ˢ E) ∉ J} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hx ↦ hx (by simpa using hE)
  rw [hem]
  exact I.bot_mem

end MapEquivInvariance

/-! ### 3. Lemmas 5.8, 5.9, and 5.10 (`paper.tex:1561-1645`) -/

section Lemmas58To510

/-- **Lemma 5.8(1)** (`lem:bnumbers-for-Fubini-products-for-left-ideal`, `paper.tex:1566,
1573-1577`): for ideals $\mathcal{I}, \mathcal{J}$ on $\mathbb{N}$ with $\mathcal{J}$ proper,
$\mathfrak{b}_\sigma(\mathcal{I} \otimes \mathcal{J}) \le \mathfrak{b}_\sigma(\mathcal{I})$. -/
theorem lem_bSigmaOne_fubiniProd_le_left (I J : Order.Ideal (Set ℕ)) [hJ : J.IsProper] :
    bSigmaOne (Order.Ideal.fubiniProd I J) ≤ bSigmaOne I := by
  rw [bSigmaOne_def, bSigmaOne_def, bSigma_def, bSigma_def]
  refine le_sInf ?_
  rintro _ ⟨ℰ, ⟨hℰsub, hℰcov⟩, rfl⟩
  let φ : (ℕ → Set ℕ) → (ℕ → Set (ℕ × ℕ)) := fun E k ↦ E k ×ˢ Set.univ
  refine (sInf_le (a := (#(φ '' ℰ) : WithTop Cardinal.{0})) ?_).trans
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
  refine ⟨φ '' ℰ, ⟨?_, fun B hB ↦ ?_⟩, rfl⟩
  · rintro _ ⟨E, hE, rfl⟩
    have hEm := mem_monoI_iff.mp (hℰsub hE)
    rw [mem_monoI_iff]
    exact ⟨fun k ↦ prod_univ_left_mem_fubiniProd (hEm.1 k),
      fun k ↦ Set.prod_mono_left (hEm.2 k)⟩
  · rw [mem_monoI_iff] at hB
    let A : ℕ → Set ℕ := fun k ↦ {n : ℕ | Prod.mk n ⁻¹' B k ∉ J}
    have hA : A ∈ monoI I := by
      rw [mem_monoI_iff]
      refine ⟨fun k ↦ Order.Ideal.mem_fubiniProd_iff.mp (hB.1 k), fun k n hn hmem ↦ ?_⟩
      exact hn (J.lower (Set.preimage_mono (hB.2 k)) hmem)
    obtain ⟨E, hE, hinf⟩ := hℰcov A hA
    refine ⟨φ E, ⟨E, hE, rfl⟩, Set.Infinite.mono ?_ hinf⟩
    intro k hk hsub
    refine hk fun n hnE ↦ ?_
    by_contra hnA
    have hex : ∃ m : ℕ, m ∉ Prod.mk n ⁻¹' B k := by
      by_contra! hmem
      have huniv : Prod.mk n ⁻¹' B k = (⊤ : Set ℕ) := Set.eq_univ_of_forall hmem
      exact hJ.top_notMem (huniv ▸ not_not.mp hnA)
    obtain ⟨m, hm⟩ := hex
    exact hm (hsub ⟨hnE, mem_univ m⟩)

/-- **Lemma 5.8(2)** (`lem:bnumbers-for-Fubini-products-for-left-ideal`, `paper.tex:1567,
1578-1579`): for ideals $\mathcal{I}, \mathcal{J}$ on $\mathbb{N}$ with $\mathcal{J}$ proper,
$\mathrm{add}_\omega(\mathcal{I} \otimes \mathcal{J}) \le \mathrm{add}_\omega(\mathcal{I})$. -/
theorem lem_addOmegaOne_fubiniProd_le_left (I J : Order.Ideal (Set ℕ)) [hJ : J.IsProper] :
    addOmegaOne (Order.Ideal.fubiniProd I J) ≤ addOmegaOne I := by
  rw [addOmegaOne_def, addOmegaOne_def, addOmega_def, addOmega_def]
  refine le_sInf ?_
  rintro _ ⟨𝒜, ⟨h𝒜sub, h𝒜cov⟩, rfl⟩
  let φ : Set ℕ → Set (ℕ × ℕ) := fun E ↦ E ×ˢ Set.univ
  refine (sInf_le (a := (#(φ '' 𝒜) : WithTop Cardinal.{0})) ?_).trans
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
  refine ⟨φ '' 𝒜, ⟨?_, fun B hB ↦ ?_⟩, rfl⟩
  · rintro _ ⟨E, hE, rfl⟩
    exact prod_univ_left_mem_fubiniProd (h𝒜sub hE)
  · let A : ℕ → Set ℕ := fun k ↦ {n : ℕ | Prod.mk n ⁻¹' B k ∉ J}
    obtain ⟨E, hE, hnot⟩ := h𝒜cov A fun k ↦ Order.Ideal.mem_fubiniProd_iff.mp (hB k)
    refine ⟨φ E, ⟨E, hE, rfl⟩, fun k hsub ↦ hnot k fun n hnE ↦ ?_⟩
    by_contra hnA
    have hex : ∃ m : ℕ, m ∉ Prod.mk n ⁻¹' B k := by
      by_contra! hmem
      have huniv : Prod.mk n ⁻¹' B k = (⊤ : Set ℕ) := Set.eq_univ_of_forall hmem
      exact hJ.top_notMem (huniv ▸ not_not.mp hnA)
    obtain ⟨m, hm⟩ := hex
    exact hm (hsub ⟨hnE, mem_univ m⟩)

/-- **Lemma 5.8** (`lem:bnumbers-for-Fubini-products-for-left-ideal`, `paper.tex:1561-1580`):
bundled upper bounds for ideals $\mathcal{I}, \mathcal{J}$ on $\mathbb{N}$ with $\mathcal{J}$
proper (in particular, free ideals). -/
theorem lem_bnumbers_fubiniProd_left (I J : Order.Ideal (Set ℕ)) [J.IsProper] :
    bSigmaOne (Order.Ideal.fubiniProd I J) ≤ bSigmaOne I ∧
    addOmegaOne (Order.Ideal.fubiniProd I J) ≤ addOmegaOne I :=
  ⟨lem_bSigmaOne_fubiniProd_le_left I J, lem_addOmegaOne_fubiniProd_le_left I J⟩

/-- **Lemma 5.9(1)** (`lem:bnumbers-for-Fubini-products-for-right-ideal`, `paper.tex:1587,
1593-1601`): for ideals $\mathcal{I}, \mathcal{J}$ on $\mathbb{N}$ with $\mathcal{I}$ proper,
$\mathfrak{b}_\sigma(\mathcal{I} \otimes \mathcal{J}) \le \mathfrak{b}_\sigma(\mathcal{J})$. -/
theorem lem_bSigmaOne_fubiniProd_le_right (I J : Order.Ideal (Set ℕ)) [hI : I.IsProper] :
    bSigmaOne (Order.Ideal.fubiniProd I J) ≤ bSigmaOne J := by
  classical
  rw [bSigmaOne_def, bSigmaOne_def, bSigma_def, bSigma_def]
  refine le_sInf ?_
  rintro _ ⟨ℰ, ⟨hℰsub, hℰcov⟩, rfl⟩
  let φ : (ℕ → Set ℕ) → (ℕ → Set (ℕ × ℕ)) := fun E k ↦ Set.univ ×ˢ E k
  refine (sInf_le (a := (#(φ '' ℰ) : WithTop Cardinal.{0})) ?_).trans
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
  refine ⟨φ '' ℰ, ⟨?_, fun B hB ↦ ?_⟩, rfl⟩
  · rintro _ ⟨E, hE, rfl⟩
    have hEm := mem_monoI_iff.mp (hℰsub hE)
    rw [mem_monoI_iff]
    exact ⟨fun k ↦ univ_prod_right_mem_fubiniProd I (hEm.1 k),
      fun k ↦ Set.prod_mono_right (hEm.2 k)⟩
  · rw [mem_monoI_iff] at hB
    have hex : ∀ k : ℕ, ∃ n : ℕ, Prod.mk n ⁻¹' B k ∈ J := by
      intro k
      by_contra hnone
      push Not at hnone
      have huniv : {n : ℕ | Prod.mk n ⁻¹' B k ∉ J} = (⊤ : Set ℕ) := eq_univ_of_forall hnone
      exact hI.top_notMem (huniv ▸ Order.Ideal.mem_fubiniProd_iff.mp (hB.1 k))
    let i : ℕ → ℕ := fun k ↦ Nat.find (hex k)
    let A : ℕ → Set ℕ := fun k ↦ Prod.mk (i k) ⁻¹' B k
    let C : ℕ → Set ℕ := fun k ↦ ⋃ j ≤ k, A j
    have hC : C ∈ monoI J := by
      rw [mem_monoI_iff]
      refine ⟨ideal_iUnion_le_mem J fun j ↦ Nat.find_spec (hex j), fun k m hm ↦ ?_⟩
      obtain ⟨j, hj, hjm⟩ := mem_iUnion₂.mp hm
      exact mem_iUnion₂.mpr ⟨j, Nat.le_succ_of_le hj, hjm⟩
    obtain ⟨E, hE, hinf⟩ := hℰcov C hC
    refine ⟨φ E, ⟨E, hE, rfl⟩, Set.Infinite.mono ?_ hinf⟩
    intro k hk hsub
    refine hk fun m hmE ↦ ?_
    exact mem_iUnion₂.mpr ⟨k, le_rfl, hsub ⟨mem_univ (i k), hmE⟩⟩

/-- **Lemma 5.9(2)** (`lem:bnumbers-for-Fubini-products-for-right-ideal`, `paper.tex:1588,
1603-1604`): for ideals $\mathcal{I}, \mathcal{J}$ on $\mathbb{N}$ with $\mathcal{I}$ proper,
$\mathrm{add}_\omega(\mathcal{I} \otimes \mathcal{J}) \le \mathrm{add}_\omega(\mathcal{J})$. -/
theorem lem_addOmegaOne_fubiniProd_le_right (I J : Order.Ideal (Set ℕ)) [hI : I.IsProper] :
    addOmegaOne (Order.Ideal.fubiniProd I J) ≤ addOmegaOne J := by
  classical
  rw [addOmegaOne_def, addOmegaOne_def, addOmega_def, addOmega_def]
  refine le_sInf ?_
  rintro _ ⟨𝒜, ⟨h𝒜sub, h𝒜cov⟩, rfl⟩
  let φ : Set ℕ → Set (ℕ × ℕ) := fun E ↦ Set.univ ×ˢ E
  refine (sInf_le (a := (#(φ '' 𝒜) : WithTop Cardinal.{0})) ?_).trans
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
  refine ⟨φ '' 𝒜, ⟨?_, fun B hB ↦ ?_⟩, rfl⟩
  · rintro _ ⟨E, hE, rfl⟩
    exact univ_prod_right_mem_fubiniProd I (h𝒜sub hE)
  · have hex : ∀ k : ℕ, ∃ n : ℕ, Prod.mk n ⁻¹' B k ∈ J := by
      intro k
      by_contra hnone
      push Not at hnone
      have huniv : {n : ℕ | Prod.mk n ⁻¹' B k ∉ J} = (⊤ : Set ℕ) := eq_univ_of_forall hnone
      exact hI.top_notMem (huniv ▸ Order.Ideal.mem_fubiniProd_iff.mp (hB k))
    let i : ℕ → ℕ := fun k ↦ Nat.find (hex k)
    let A : ℕ → Set ℕ := fun k ↦ Prod.mk (i k) ⁻¹' B k
    obtain ⟨E, hE, hnot⟩ := h𝒜cov A fun k ↦ Nat.find_spec (hex k)
    refine ⟨φ E, ⟨E, hE, rfl⟩, fun k hsub ↦ hnot k fun m hmE ↦ ?_⟩
    exact hsub ⟨mem_univ (i k), hmE⟩

/-- **Lemma 5.9** (`lem:bnumbers-for-Fubini-products-for-right-ideal`, `paper.tex:1582-1605`):
bundled upper bounds for ideals $\mathcal{I}, \mathcal{J}$ on $\mathbb{N}$ with $\mathcal{I}$
proper (in particular, free ideals). -/
theorem lem_bnumbers_fubiniProd_right (I J : Order.Ideal (Set ℕ)) [I.IsProper] :
    bSigmaOne (Order.Ideal.fubiniProd I J) ≤ bSigmaOne J ∧
    addOmegaOne (Order.Ideal.fubiniProd I J) ≤ addOmegaOne J :=
  ⟨lem_bSigmaOne_fubiniProd_le_right I J, lem_addOmegaOne_fubiniProd_le_right I J⟩

/-- **Lemma 5.10** (`lem:bnumbers-for-Fubini-products-for-left-right-ideal`,
`paper.tex:1607-1645`): for a free ideal $\mathcal{I}$ and arbitrary ideal $\mathcal{J}$ on
$\mathbb{N}$, $\min\{\mathfrak{b}_\sigma(\mathcal{I}), \mathfrak{b}_\sigma(\mathcal{J})\} \le
\mathfrak{b}_\sigma(\mathcal{I} \otimes \mathcal{J})$. -/
theorem lem_min_bSigmaOne_le_bSigmaOne_fubiniProd (I J : Order.Ideal (Set ℕ)) [hI : I.IsFree] :
    min (bSigmaOne I) (bSigmaOne J) ≤ bSigmaOne (Order.Ideal.fubiniProd I J) := by
  classical
  refine withTop_card_le_of_forall_coe_lt fun κ hκ ↦ ?_
  rw [lt_min_iff] at hκ
  obtain ⟨hκI, hκJ⟩ := hκ
  have hκb : κ < Cardinal.boundingNumber :=
    WithTop.coe_lt_coe.mp ((bSigmaOne_def I ▸ hκI).trans_le (bSigma_le_boundingNumber I I))
  rw [bSigmaOne_def, bSigma_def, coe_lt_sInf_card_iff]
  rintro ℰ hℰcard ⟨hℰsub, hℰcov⟩
  let D : (ℕ → Set (ℕ × ℕ)) → ℕ → Set ℕ := fun E k ↦ {m : ℕ | Prod.mk m ⁻¹' E k ∉ J}
  have hDsub : D '' ℰ ⊆ monoI I := by
    rintro _ ⟨E, hE, rfl⟩
    rw [mem_monoI_iff]
    have hEm := mem_monoI_iff.mp (hℰsub hE)
    refine ⟨fun k ↦ Order.Ideal.mem_fubiniProd_iff.mp (hEm.1 k), fun k m hm hmem ↦ ?_⟩
    exact hm (J.lower (Set.preimage_mono (hEm.2 k)) hmem)
  have hDcard : #(D '' ℰ) ≤ κ := Cardinal.mk_image_le.trans hℰcard
  have hκI_sInf : (κ : WithTop Cardinal.{0}) < sInf {(#𝒜 : WithTop Cardinal.{0}) |
      (𝒜 : Set (ℕ → Set ℕ))
      (_ : 𝒜 ⊆ monoI I ∧ ∀ A ∈ monoI I, ∃ E ∈ 𝒜, {n : ℕ | ¬ E n ⊆ A n}.Infinite)} := by
    simpa only [bSigmaOne_def, bSigma_def] using hκI
  have hDnot : ¬ (D '' ℰ ⊆ monoI I ∧
      ∀ B ∈ monoI I, ∃ F ∈ D '' ℰ, {k : ℕ | ¬ F k ⊆ B k}.Infinite) :=
    (coe_lt_sInf_card_iff.mp hκI_sInf) (D '' ℰ) hDcard
  have hexB : ∃ B ∈ monoI I, ∀ E ∈ ℰ, {k : ℕ | ¬ D E k ⊆ B k}.Finite := by
    by_contra hnone
    push Not at hnone
    exact hDnot ⟨hDsub, fun B hB ↦ let ⟨E, hE, hinf⟩ := hnone B hB; ⟨D E, ⟨E, hE, rfl⟩, hinf⟩⟩
  obtain ⟨B, hBI, hBfin⟩ := hexB
  let C : (ℕ → Set (ℕ × ℕ)) → ℕ → ℕ → Set ℕ :=
    fun E n k ↦ if n ∉ D E k then Prod.mk n ⁻¹' E k else ∅
  let U : ℕ → (ℕ → Set (ℕ × ℕ)) → ℕ → Set ℕ := fun n E k ↦ ⋃ i ≤ k, C E n i
  have hUsub : ∀ n : ℕ, U n '' ℰ ⊆ monoI J := by
    intro n
    rintro _ ⟨E, hE, rfl⟩
    rw [mem_monoI_iff]
    refine ⟨ideal_iUnion_le_mem J fun i ↦ ?_, fun k y hy ↦ ?_⟩
    · by_cases hn : n ∈ D E i
      · simp only [C, hn, not_true_eq_false, ↓reduceIte]
        exact J.bot_mem
      · simp only [C, hn, not_false_eq_true, ↓reduceIte]
        exact not_not.mp hn
    · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨i, Nat.le_succ_of_le hi, hyi⟩
  have hκJ_sInf : (κ : WithTop Cardinal.{0}) < sInf {(#𝒜 : WithTop Cardinal.{0}) |
      (𝒜 : Set (ℕ → Set ℕ))
      (_ : 𝒜 ⊆ monoI J ∧ ∀ A ∈ monoI J, ∃ E ∈ 𝒜, {n : ℕ | ¬ E n ⊆ A n}.Infinite)} := by
    simpa only [bSigmaOne_def, bSigma_def] using hκJ
  have hUn : ∀ n : ℕ, ∃ Bn ∈ monoI J, ∀ E ∈ ℰ, {k : ℕ | ¬ U n E k ⊆ Bn k}.Finite := by
    intro n
    have hnot : ¬ (U n '' ℰ ⊆ monoI J ∧
        ∀ Bn ∈ monoI J, ∃ F ∈ U n '' ℰ, {k : ℕ | ¬ F k ⊆ Bn k}.Infinite) :=
      (coe_lt_sInf_card_iff.mp hκJ_sInf)
        (U n '' ℰ) (Cardinal.mk_image_le.trans hℰcard)
    by_contra hnone
    push Not at hnone
    exact hnot ⟨hUsub n, fun Bn hBn ↦ let ⟨E, hE, hinf⟩ := hnone Bn hBn
      ⟨U n E, ⟨E, hE, rfl⟩, hinf⟩⟩
  choose Bn hBnJ hBnfin using hUn
  let f : ℰ → ℕ → ℕ := fun E n ↦ (hBnfin n E.1 E.2).toFinset.sup id + 1
  have hfcard : #(Set.range f) < Cardinal.boundingNumber :=
    Cardinal.mk_range_le.trans_lt (hℰcard.trans_lt hκb)
  obtain ⟨g, hg⟩ := Topology.isEventuallyBoundedSeq_iff.mp
    (Cardinal.isEventuallyBoundedSeq_of_card_lt_boundingNumber hfcard)
  let A : ℕ → Set (ℕ × ℕ) :=
    fun k ↦ (B k ×ˢ Set.univ) ∪ {p : ℕ × ℕ | p.2 ∈ Bn p.1 k ∪ Bn p.1 (g p.1)}
  have hA : A ∈ monoI (Order.Ideal.fubiniProd I J) := by
    rw [mem_monoI_iff]
    refine ⟨fun k ↦ (Order.Ideal.fubiniProd I J).sup_mem
        (prod_univ_left_mem_fubiniProd ((mem_monoI_iff.mp hBI).1 k)) ?_,
      fun k p hp ↦ ?_⟩
    · rw [Order.Ideal.mem_fubiniProd_iff]
      have hem : {n : ℕ | Prod.mk n ⁻¹' {p : ℕ × ℕ | p.2 ∈ Bn p.1 k ∪ Bn p.1 (g p.1)} ∉ J} =
          ∅ := Set.eq_empty_of_forall_notMem fun n hn ↦
        hn (J.sup_mem ((mem_monoI_iff.mp (hBnJ n)).1 k) ((mem_monoI_iff.mp (hBnJ n)).1 (g n)))
      exact hem ▸ I.bot_mem
    · rcases hp with ⟨hp1, _⟩ | hp2
      · exact Or.inl ⟨(mem_monoI_iff.mp hBI).2 k hp1, mem_univ _⟩
      · rcases hp2 with hp2k | hp2g
        · exact Or.inr (Or.inl ((mem_monoI_iff.mp (hBnJ p.1)).2 k hp2k))
        · exact Or.inr (Or.inr hp2g)
  obtain ⟨E, hE, hEinf⟩ := hℰcov A hA
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hg (f ⟨E, hE⟩) ⟨⟨E, hE⟩, rfl⟩)
  let M₁ : ℕ := (hBfin E hE).toFinset.sup id + 1
  let M₂ : ℕ := (Finset.range n₀).sup (f ⟨E, hE⟩)
  let m : ℕ := max M₁ M₂
  refine hEinf ((Set.finite_lt_nat m).subset fun k hk ↦ ?_)
  change k < m
  by_contra! hkm
  refine hk fun ⟨x, y⟩ hxyE ↦ ?_
  by_cases hxD : x ∈ D E k
  · refine Or.inl ⟨?_, mem_univ y⟩
    by_contra hxB
    have hk_lt : k < M₁ := Nat.lt_succ_of_le
      (Finset.le_sup (f := id) ((hBfin E hE).mem_toFinset.mpr fun hsub ↦ hxB (hsub hxD)))
    omega
  · by_cases hfk : f ⟨E, hE⟩ x ≤ k
    · have hUk : U x E k ⊆ Bn x k := by
        by_contra hnot
        have hk_lt : k < f ⟨E, hE⟩ x :=
          Nat.lt_succ_of_le (Finset.le_sup (f := id) ((hBnfin x E hE).mem_toFinset.mpr hnot))
        omega
      have hyC : y ∈ C E x k := by dsimp only [C]; split_ifs; exact hxyE
      exact Or.inr (Or.inl (hUk (mem_iUnion₂.mpr ⟨k, le_rfl, hyC⟩)))
    · have hxn₀ : n₀ ≤ x := by
        by_contra! hlt
        have hf_le : f ⟨E, hE⟩ x ≤ M₂ :=
          Finset.le_sup (f := f ⟨E, hE⟩) (Finset.mem_range.mpr hlt)
        omega
      have hfg : f ⟨E, hE⟩ x ≤ g x := hn₀ x hxn₀
      have hUg : U x E (g x) ⊆ Bn x (g x) := by
        by_contra hnot
        have hg_lt : g x < f ⟨E, hE⟩ x :=
          Nat.lt_succ_of_le (Finset.le_sup (f := id) ((hBnfin x E hE).mem_toFinset.mpr hnot))
        omega
      have hyC : y ∈ C E x k := by dsimp only [C]; split_ifs; exact hxyE
      have hkg : k ≤ g x := le_trans (Nat.lt_of_not_le hfk).le hfg
      exact Or.inr (Or.inr (hUg (mem_iUnion₂.mpr ⟨k, hkg, hyC⟩)))

end Lemmas58To510

/-! ### 4. Theorem 5.11 and Example 5.12 (`paper.tex:1648-1698`) -/

section Theorem511AndExample512

/-- Direct proof under standard Lean axioms of **Theorem 5.11(1)**
(`thm:bnumbers-for-Fubini-products`, `paper.tex:1653`): for any free ideal $\mathcal{I}$ and proper
ideal $\mathcal{J}$ on $\mathbb{N}$, $\mathfrak{b}_s(\mathcal{I} \otimes \mathcal{J}) =
\mathfrak{b}_s(\mathcal{I})$, proved via Galois--Tukey maps on
$\mathcal{D}_{\mathcal{I} \otimes \mathcal{J}}$ and $\mathcal{D}_{\mathcal{I}}$. -/
theorem thm_bSubSOne_fubiniProd (I J : Order.Ideal (Set ℕ)) [hI : I.IsFree] [hJ : J.IsProper] :
    bSubSOne (Order.Ideal.fubiniProd I J) = bSubSOne I := by
  classical
  let K : Order.Ideal (Set ℕ) := (Order.Ideal.fubiniProd I J).mapEquiv Nat.pairEquiv
  have hKfree : K.IsFree :=
    (isFree_fubiniProd_of_isFree_of_isProper hI hJ).mapEquiv Nat.pairEquiv
  have hIJ_eq : bSubSOne (Order.Ideal.fubiniProd I J) =
      vojtasB ((geIdealRel (Order.Ideal.fubiniProd I J)).restrict
        (dSet (Order.Ideal.fubiniProd I J)) (dSet (Order.Ideal.fubiniProd I J))) := by
    rw [← bSubSOne_mapEquiv Nat.pairEquiv (Order.Ideal.fubiniProd I J), bSubSOne_def,
      thm_bSubS_eq_vojtasB_ge K K K]
    exact vojtasB_geIdealRel_mapEquiv Nat.pairEquiv
      (Order.Ideal.fubiniProd I J) (Order.Ideal.fubiniProd I J) (Order.Ideal.fubiniProd I J)
  have hI_eq : bSubSOne I = vojtasB ((geIdealRel I).restrict (dSet I) (dSet I)) := by
    rw [bSubSOne_def, thm_bSubS_eq_vojtasB_ge I I I]
  rw [hIJ_eq, hI_eq]
  let Φ : (ℕ → ℕ) → (ℕ × ℕ → ℕ) := fun x p ↦ x p.1
  have hΦ_mem : ∀ {x : ℕ → ℕ}, x ∈ dSet I → Φ x ∈ dSet (Order.Ideal.fubiniProd I J) := by
    intro x hx
    rw [mem_dSet_iff]
    intro k
    have heq : Φ x ⁻¹' {k} = (x ⁻¹' {k}) ×ˢ Set.univ := by ext p; simp [Φ]
    rw [heq]
    exact prod_univ_left_mem_fubiniProd (mem_dSet_iff.mp hx k)
  refine le_antisymm ?_ ?_
  · rw [vojtasB_def, vojtasB_def]
    refine le_sInf ?_
    rintro _ ⟨B, hB, rfl⟩
    rw [isVojtasUnbounded_iff, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
      geIdealRel_dom, geIdealRel_ran, univ_inter] at hB
    have hid : (id : ℕ → ℕ) ∈ dSet I := mem_dSet_iff.mpr fun k ↦ hI.singleton_mem k
    obtain ⟨x₀, hx₀B, _⟩ := hB.2 id hid
    refine (sInf_le (a := (#(Φ '' B) : WithTop Cardinal.{0})) ?_).trans
      (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
    refine ⟨Φ '' B, isVojtasUnbounded_iff.mpr ?_, rfl⟩
    rw [VojtasRel.restrict_dom, VojtasRel.restrict_ran, geIdealRel_dom, geIdealRel_ran,
      univ_inter]
    refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact hΦ_mem (hB.1 hx), fun y hy ↦ ?_⟩
    let S : Set ℕ := {n : ℕ | ∀ k : ℕ, {m : ℕ | y (n, m) ≤ k} ∈ J}
    by_cases hSI : S ∈ I
    · have hex_k : ∀ n : ℕ, n ∉ S → ∃ k : ℕ, {m : ℕ | y (n, m) ≤ k} ∉ J := by
        intro n hnS; simpa only [S, mem_ofPred_eq, not_forall] using hnS
      let ψ : ℕ → ℕ := fun n ↦ if h : n ∉ S then Nat.find (hex_k n h) else 0
      have hψ : ψ ∈ dSet I := by
        rw [mem_dSet_iff_sublevel]
        intro k
        refine I.lower (show {n : ℕ | ψ n ≤ k} ⊆
            S ∪ ⋃ j ≤ k, {n : ℕ | Prod.mk n ⁻¹' (y ⁻¹' {j}) ∉ J} from fun n hn ↦ ?_)
          (I.sup_mem hSI (ideal_iUnion_le_mem I
            (fun j ↦ Order.Ideal.mem_fubiniProd_iff.mp (mem_dSet_iff.mp hy j)) k))
        by_cases hnS : n ∈ S
        · exact Or.inl hnS
        · refine Or.inr ?_
          change ψ n ≤ k at hn
          have hnotJ : {m : ℕ | y (n, m) ≤ ψ n} ∉ J := by
            simpa only [ψ, dite_eq_left hnS] using Nat.find_spec (hex_k n hnS)
          have hnotJk : {m : ℕ | y (n, m) ≤ k} ∉ J := fun hkJ ↦
            hnotJ (J.lower (fun m (hm : y (n, m) ≤ ψ n) ↦
              show y (n, m) ≤ k from le_trans hm hn) hkJ)
          exact mem_iUnion_slice_notMem_of_sublevel_notMem hnotJk
      obtain ⟨x, hxB, hnot⟩ := hB.2 ψ hψ
      rw [VojtasRel.restrict_rel, geIdealRel_rel] at hnot
      refine ⟨Φ x, ⟨x, hxB, rfl⟩, fun hrel ↦ hnot ?_⟩
      rw [VojtasRel.restrict_rel, geIdealRel_rel, Order.Ideal.mem_fubiniProd_iff] at hrel
      refine I.lower (fun n hn ↦ ?_) hrel
      change x n < ψ n at hn
      have hleJ : {m : ℕ | y (n, m) ≤ x n} ∈ J := by
        by_cases hnS : n ∈ S
        · exact hnS (x n)
        · have hspec : ψ n = Nat.find (hex_k n hnS) := dite_eq_left hnS
          rw [hspec] at hn
          exact not_not.mp (Nat.find_min (hex_k n hnS) hn)
      have hcompl : {m : ℕ | Φ x (n, m) < y (n, m)}ᶜ = {m : ℕ | y (n, m) ≤ x n} := by
        ext m; simp [Φ]
      change {m : ℕ | Φ x (n, m) < y (n, m)} ∉ J
      exact hJ.notMem_of_compl_mem (hcompl ▸ hleJ)
    · refine ⟨Φ x₀, ⟨x₀, hx₀B, rfl⟩, fun hrel ↦ hSI ?_⟩
      rw [VojtasRel.restrict_rel, geIdealRel_rel, Order.Ideal.mem_fubiniProd_iff] at hrel
      refine I.lower (fun n hnS ↦ ?_) hrel
      have hcompl : {m : ℕ | Φ x₀ (n, m) < y (n, m)}ᶜ = {m : ℕ | y (n, m) ≤ x₀ n} := by
        ext m; simp [Φ]
      change {m : ℕ | Φ x₀ (n, m) < y (n, m)} ∉ J
      exact hJ.notMem_of_compl_mem (hcompl ▸ hnS (x₀ n))
  · let T : (ℕ × ℕ → ℕ) → Set ℕ := fun x ↦ {n : ℕ | ∀ k : ℕ, {m : ℕ | x (n, m) ≤ k} ∈ J}
    have hex_k : ∀ (x : ℕ × ℕ → ℕ) (n : ℕ), n ∉ T x → ∃ k : ℕ, {m : ℕ | x (n, m) ≤ k} ∉ J := by
      intro x n hnT; simpa only [T, mem_ofPred_eq, not_forall] using hnT
    let φ : (ℕ × ℕ → ℕ) → ℕ → ℕ := fun x n ↦ if h : n ∉ T x then Nat.find (hex_k x n h) else n
    refine vojtasB_le_of_galoisTukey φ Φ (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      (fun x _ y _ hrel ↦ ?_)
    · simp only [VojtasRel.restrict_dom, geIdealRel_dom, univ_inter] at hx ⊢
      rw [mem_dSet_iff_sublevel]
      intro k
      refine I.lower (show {n : ℕ | φ x n ≤ k} ⊆
          Set.Iic k ∪ ⋃ j ≤ k, {n : ℕ | Prod.mk n ⁻¹' (x ⁻¹' {j}) ∉ J} from fun n hn ↦ ?_)
        (I.sup_mem (hI.finite_mem (Set.finite_le_nat k)) (ideal_iUnion_le_mem I
          (fun j ↦ Order.Ideal.mem_fubiniProd_iff.mp (mem_dSet_iff.mp hx j)) k))
      change φ x n ≤ k at hn
      by_cases hnT : n ∈ T x
      · simp only [φ, dite_eq_right (not_not.mpr hnT)] at hn
        exact Or.inl (Set.mem_Iic.mpr hn)
      · refine Or.inr ?_
        have hnotJ : {m : ℕ | x (n, m) ≤ φ x n} ∉ J := by
          simpa only [φ, dite_eq_left hnT] using Nat.find_spec (hex_k x n hnT)
        have hnotJk : {m : ℕ | x (n, m) ≤ k} ∉ J := fun hkJ ↦
          hnotJ (J.lower (fun m (hm : x (n, m) ≤ φ x n) ↦
            show x (n, m) ≤ k from le_trans hm hn) hkJ)
        exact mem_iUnion_slice_notMem_of_sublevel_notMem hnotJk
    · simp only [VojtasRel.restrict_ran, geIdealRel_ran, univ_inter] at hy ⊢
      exact hΦ_mem hy
    · rw [VojtasRel.restrict_rel, geIdealRel_rel] at hrel ⊢
      rw [Order.Ideal.mem_fubiniProd_iff]
      refine I.lower (fun n hn ↦ ?_) hrel
      have hy_pos : y n ≠ 0 := by
        intro hy0
        have hemp : Prod.mk n ⁻¹' {i : ℕ × ℕ | x i < Φ y i} = ∅ :=
          Set.eq_empty_of_forall_notMem fun m hm ↦ by simp [Φ, hy0] at hm
        exact hn (hemp ▸ J.bot_mem)
      have heq_sub : {m : ℕ | x (n, m) ≤ y n - 1} = {m : ℕ | x (n, m) < Φ y (n, m)} := by
        ext m; change x (n, m) ≤ y n - 1 ↔ x (n, m) < y n; omega
      have hnotJ : {m : ℕ | x (n, m) ≤ y n - 1} ∉ J := heq_sub ▸ hn
      have hnT : n ∉ T x := fun hT ↦ hnotJ (hT (y n - 1))
      have hle : φ x n ≤ y n - 1 := by
        simpa only [φ, dite_eq_left hnT] using Nat.find_min' (hex_k x n hnT) hnotJ
      change φ x n < y n
      omega

/-- **Theorem 5.11(2)** (`thm:bnumbers-for-Fubini-products`, `paper.tex:1654`): for any free
ideal $\mathcal{I}$ and proper ideal $\mathcal{J}$ on $\mathbb{N}$,
$\mathfrak{b}_\sigma(\mathcal{I} \otimes \mathcal{J}) =
\min\{\mathfrak{b}_\sigma(\mathcal{I}), \mathfrak{b}_\sigma(\mathcal{J})\}$. -/
theorem thm_bSigmaOne_fubiniProd (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsProper] :
    bSigmaOne (Order.Ideal.fubiniProd I J) = min (bSigmaOne I) (bSigmaOne J) :=
  le_antisymm
    (le_min (lem_bSigmaOne_fubiniProd_le_left I J) (lem_bSigmaOne_fubiniProd_le_right I J))
    (lem_min_bSigmaOne_le_bSigmaOne_fubiniProd I J)

/-- **Theorem 5.11(3)** (`thm:bnumbers-for-Fubini-products`, `paper.tex:1656`): for proper ideals
$\mathcal{I}, \mathcal{J}$ on $\mathbb{N}$, $\mathrm{add}_\omega(\mathcal{I} \otimes \mathcal{J})
\le \min\{\mathrm{add}_\omega(\mathcal{I}), \mathrm{add}_\omega(\mathcal{J})\}$. -/
theorem thm_addOmegaOne_fubiniProd (I J : Order.Ideal (Set ℕ)) [I.IsProper] [J.IsProper] :
    addOmegaOne (Order.Ideal.fubiniProd I J) ≤ min (addOmegaOne I) (addOmegaOne J) :=
  le_min (lem_addOmegaOne_fubiniProd_le_left I J) (lem_addOmegaOne_fubiniProd_le_right I J)

/-- **Theorem 5.11** (`thm:bnumbers-for-Fubini-products`, `paper.tex:1648-1666`): bundled Fubini
product formulas for $\mathfrak{b}_s$, $\mathfrak{b}_\sigma$, and $\mathrm{add}_\omega$ on free
ideals $\mathcal{I}, \mathcal{J}$ on $\mathbb{N}$. -/
theorem thm_bnumbers_fubiniProd (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree] :
    bSubSOne (Order.Ideal.fubiniProd I J) = bSubSOne I ∧
    bSigmaOne (Order.Ideal.fubiniProd I J) = min (bSigmaOne I) (bSigmaOne J) ∧
    addOmegaOne (Order.Ideal.fubiniProd I J) ≤ min (addOmegaOne I) (addOmegaOne J) :=
  ⟨thm_bSubSOne_fubiniProd I J, thm_bSigmaOne_fubiniProd I J, thm_addOmegaOne_fubiniProd I J⟩

/-- **Example 5.12** (`exm:add-omega-for-FINxFIN`, `paper.tex:1671-1698`):
$\mathrm{add}_\omega(\mathrm{Fin} \otimes \mathrm{Fin}) = \mathfrak{b}$, whereas
$\mathrm{add}_\omega(\mathrm{Fin}) = \infty$. -/
theorem exm_addOmegaOne_finite_fubiniProd_finite :
    addOmegaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (Order.Ideal.finite ℕ)) =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
    addOmegaOne (Order.Ideal.finite ℕ) = ⊤ := by
  classical
  refine ⟨le_antisymm ?_ ?_, erratum_cor55_finite_addOmegaOne_eq_top⟩
  · obtain ⟨ℱ, hℱunb, hℱcard⟩ := Cardinal.exists_not_isEventuallyBoundedSeq_card_eq
    let A : (ℕ → ℕ) → Set (ℕ × ℕ) := fun f ↦ {p : ℕ × ℕ | p.2 ≤ f p.1}
    rw [addOmegaOne_def, addOmega_def]
    refine (sInf_le (a := (#(A '' ℱ) : WithTop Cardinal.{0})) ?_).trans
      (WithTop.coe_le_coe.mpr (Cardinal.mk_image_le.trans_eq hℱcard))
    refine ⟨A '' ℱ, ⟨?_, fun B hB ↦ ?_⟩, rfl⟩
    · rintro _ ⟨f, _, rfl⟩
      rw [SetLike.mem_coe, Order.Ideal.mem_fubiniProd_iff]
      have hem : {n : ℕ | Prod.mk n ⁻¹' A f ∉ Order.Ideal.finite ℕ} = ∅ :=
        Set.eq_empty_of_forall_notMem fun n hn ↦ hn
          (Order.Ideal.mem_finite.mpr (Set.finite_le_nat (f n)))
      exact hem ▸ (Order.Ideal.finite ℕ).bot_mem
    · have hfin_set : ∀ k : ℕ, {n : ℕ | ¬ (Prod.mk n ⁻¹' B k).Finite}.Finite := fun k ↦ by
        simpa only [Order.Ideal.mem_finite] using
          Order.Ideal.mem_finite.mp (Order.Ideal.mem_fubiniProd_iff.mp (hB k))
      let n₀ : ℕ → ℕ := fun k ↦ (hfin_set k).toFinset.sup id + 1
      let g : ℕ → ℕ → ℕ := fun k n ↦
        if h : (Prod.mk n ⁻¹' B k).Finite then h.toFinset.sup id else 0
      obtain ⟨G, hG⟩ := Topology.isEventuallyBoundedSeq_iff.mp
        (Cardinal.isEventuallyBoundedSeq_of_countable (Set.countable_range g))
      obtain ⟨f, hf, hfreq⟩ := Topology.not_isEventuallyBoundedSeq_iff.mp hℱunb G
      refine ⟨A f, ⟨f, hf, rfl⟩, fun k hsub ↦ ?_⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hG (g k) ⟨k, rfl⟩)
      obtain ⟨n, hn_ge, hnf⟩ := Filter.frequently_atTop.mp hfreq (max N (n₀ k))
      have hfin_n : (Prod.mk n ⁻¹' B k).Finite := by
        by_contra hinf
        have hn_lt : n < n₀ k :=
          Nat.lt_succ_of_le (Finset.le_sup (f := id) ((hfin_set k).mem_toFinset.mpr hinf))
        omega
      have hgn : g k n = hfin_n.toFinset.sup id := dite_eq_left hfin_n
      have hmem : (n, f n) ∈ B k := hsub (by simp [A])
      have hle_g : f n ≤ g k n := by
        rw [hgn]
        exact Finset.le_sup (f := id) (hfin_n.mem_toFinset.mpr hmem)
      have hle_G : g k n ≤ G n := hN n (le_trans (le_max_left N (n₀ k)) hn_ge)
      omega
  · rw [addOmegaOne_def, addOmega_def]
    refine le_sInf ?_
    rintro _ ⟨𝒜, ⟨h𝒜sub, h𝒜cov⟩, rfl⟩
    rw [WithTop.coe_le_coe]
    by_contra! hlt
    have hfin_set : ∀ A : 𝒜, {n : ℕ | ¬ (Prod.mk n ⁻¹' A.1).Finite}.Finite := fun A ↦ by
      simpa only [Order.Ideal.mem_finite] using
        Order.Ideal.mem_finite.mp (Order.Ideal.mem_fubiniProd_iff.mp (h𝒜sub A.2))
    let nA : 𝒜 → ℕ := fun A ↦ (hfin_set A).toFinset.sup id + 1
    let fA : 𝒜 → ℕ → ℕ := fun A n ↦
      if h : (Prod.mk n ⁻¹' A.1).Finite then h.toFinset.sup id else 0
    have hfcard : #(Set.range fA) < Cardinal.boundingNumber :=
      Cardinal.mk_range_le.trans_lt hlt
    obtain ⟨g, hg⟩ := Topology.isEventuallyBoundedSeq_iff.mp
      (Cardinal.isEventuallyBoundedSeq_of_card_lt_boundingNumber hfcard)
    choose kA hkA using fun A : 𝒜 ↦ Filter.eventually_atTop.mp (hg (fA A) ⟨A, rfl⟩)
    let B : ℕ → Set (ℕ × ℕ) := fun m ↦ {p : ℕ × ℕ | p.1 < m} ∪ {p : ℕ × ℕ | p.2 ≤ g p.1}
    have hB : ∀ m : ℕ, B m ∈ Order.Ideal.fubiniProd (Order.Ideal.finite ℕ)
        (Order.Ideal.finite ℕ) := by
      intro m
      refine (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (Order.Ideal.finite ℕ)).sup_mem
        (Order.Ideal.mem_fubiniProd_iff.mpr (Order.Ideal.mem_finite.mpr
          ((Set.finite_lt_nat m).subset fun n hn ↦ ?_)))
        (Order.Ideal.mem_fubiniProd_iff.mpr ?_)
      · change n < m
        by_contra! hmn
        have hemp : Prod.mk n ⁻¹' {p : ℕ × ℕ | p.1 < m} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h ↦ not_lt_of_ge hmn h
        exact hn (hemp ▸ (Order.Ideal.finite ℕ).bot_mem)
      · have hem : {n : ℕ | Prod.mk n ⁻¹' {p : ℕ × ℕ | p.2 ≤ g p.1} ∉
            Order.Ideal.finite ℕ} = ∅ := Set.eq_empty_of_forall_notMem fun n hn ↦
          hn (Order.Ideal.mem_finite.mpr (Set.finite_le_nat (g n)))
        exact hem ▸ (Order.Ideal.finite ℕ).bot_mem
    obtain ⟨A, hA, hAnot⟩ := h𝒜cov B hB
    let m : ℕ := max (nA ⟨A, hA⟩) (kA ⟨A, hA⟩)
    refine hAnot m fun ⟨i, j⟩ hij ↦ ?_
    by_cases him : i < m
    · exact Or.inl him
    · refine Or.inr ?_
      have hi_n : nA ⟨A, hA⟩ ≤ i := le_trans (le_max_left _ _) (Nat.le_of_not_lt him)
      have hi_k : kA ⟨A, hA⟩ ≤ i := le_trans (le_max_right _ _) (Nat.le_of_not_lt him)
      have hfin_i : (Prod.mk i ⁻¹' A).Finite := by
        by_contra hinf
        have hi_lt : i < nA ⟨A, hA⟩ :=
          Nat.lt_succ_of_le (Finset.le_sup (f := id)
            ((hfin_set ⟨A, hA⟩).mem_toFinset.mpr hinf))
        omega
      have hj_sup : j ≤ hfin_i.toFinset.sup id :=
        Finset.le_sup (f := id) (hfin_i.mem_toFinset.mpr hij)
      have hfa_eq : fA ⟨A, hA⟩ i = hfin_i.toFinset.sup id := dite_eq_left hfin_i
      exact le_trans hj_sup (hfa_eq ▸ hkA ⟨A, hA⟩ i hi_k)

end Theorem511AndExample512

/-! ### 5. Section 5.3 Prerequisites for $\{\emptyset\} \otimes \mathrm{Fin}$
(`paper.tex:1727, 1752-1756`) -/

section BotFubiniProdFinite

/-- $\mathrm{add}^*(\{\emptyset\} \otimes \mathrm{Fin}) = \mathfrak{b}$ (needed for Theorem
5.13(6), `paper.tex:1727, 1753`). -/
theorem addStar_bot_fubiniProd_finite_eq_boundingNumber :
    Order.Ideal.addStar
      (Order.Ideal.fubiniProd (⊥ : Order.Ideal (Set ℕ)) (Order.Ideal.finite ℕ)) =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
  classical
  let I := Order.Ideal.fubiniProd (⊥ : Order.Ideal (Set ℕ)) (Order.Ideal.finite ℕ)
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱunb, hℱcard⟩ := Cardinal.exists_not_isEventuallyBoundedSeq_card_eq
    let A : (ℕ → ℕ) → Set (ℕ × ℕ) := fun f ↦ {p : ℕ × ℕ | p.2 ≤ f p.1}
    refine (Order.Ideal.addStar_le_of_forall_exists_diff_infinite (I := I)
      (𝒜 := A '' ℱ) ?_ fun B hB ↦ ?_).trans
      (WithTop.coe_le_coe.mpr (Cardinal.mk_image_le.trans_eq hℱcard))
    · rintro _ ⟨f, _, rfl⟩
      exact Order.Ideal.mem_bot_fubiniProd_left_iff.mpr fun n ↦
        Order.Ideal.mem_finite.mpr (Set.finite_le_nat (f n))
    · have hfin : ∀ n : ℕ, (Prod.mk n ⁻¹' B).Finite := fun n ↦
        Order.Ideal.mem_finite.mp (Order.Ideal.mem_bot_fubiniProd_left_iff.mp hB n)
      let g : ℕ → ℕ := fun n ↦ (hfin n).toFinset.sup id
      obtain ⟨f, hf, hfreq⟩ := Topology.not_isEventuallyBoundedSeq_iff.mp hℱunb g
      refine ⟨A f, ⟨f, hf, rfl⟩, ?_⟩
      have hinf : {n : ℕ | g n < f n}.Infinite := by
        rw [Set.infinite_iff_exists_gt]
        intro N
        obtain ⟨n, hn, hgn⟩ := Filter.frequently_atTop.mp hfreq (N + 1)
        exact ⟨n, hgn, by omega⟩
      refine (hinf.image (f := fun n ↦ (n, f n)) fun _ _ _ _ h ↦ (Prod.mk.inj h).1).mono ?_
      rintro _ ⟨n, hn, rfl⟩
      refine ⟨by simp [A], fun hBmem ↦ ?_⟩
      have hle := Finset.le_sup (f := id) ((hfin n).mem_toFinset.mpr hBmem)
      exact not_lt_of_ge hle hn
  · rw [Order.Ideal.addStar_def]
    refine le_sInf ?_
    rintro _ ⟨𝒜, ⟨h𝒜sub, h𝒜cov⟩, rfl⟩
    rw [WithTop.coe_le_coe]
    by_contra! hlt
    have hfin : ∀ (A : 𝒜) (n : ℕ), (Prod.mk n ⁻¹' A.1).Finite := fun A n ↦
      Order.Ideal.mem_finite.mp (Order.Ideal.mem_bot_fubiniProd_left_iff.mp (h𝒜sub A.2) n)
    let fA : 𝒜 → ℕ → ℕ := fun A n ↦ (hfin A n).toFinset.sup id
    have hfcard : #(Set.range fA) < Cardinal.boundingNumber :=
      Cardinal.mk_range_le.trans_lt hlt
    obtain ⟨g, hg⟩ := Topology.isEventuallyBoundedSeq_iff.mp
      (Cardinal.isEventuallyBoundedSeq_of_card_lt_boundingNumber hfcard)
    let B : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.2 ≤ g p.1}
    have hBI : B ∈ I := Order.Ideal.mem_bot_fubiniProd_left_iff.mpr fun n ↦
      Order.Ideal.mem_finite.mpr (Set.finite_le_nat (g n))
    obtain ⟨A, hA, hAinf⟩ := h𝒜cov B hBI
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hg (fA ⟨A, hA⟩) ⟨⟨A, hA⟩, rfl⟩)
    refine hAinf (((Set.finite_lt_nat n₀).biUnion fun n _ ↦
      (hfin ⟨A, hA⟩ n).image (Prod.mk n)).subset ?_)
    rintro ⟨n, m⟩ ⟨hmA, hmB⟩
    have hn_lt : n < n₀ := by
      by_contra! hn_ge
      have hle_f : m ≤ fA ⟨A, hA⟩ n :=
        Finset.le_sup (f := id) ((hfin ⟨A, hA⟩ n).mem_toFinset.mpr hmA)
      exact hmB (le_trans hle_f (hn₀ n hn_ge))
    exact mem_biUnion hn_lt ⟨m, hmA, rfl⟩

/-- $\mathfrak{b}_s(\{\emptyset\} \otimes \mathrm{Fin}) = \mathfrak{b}$ (needed for Theorem
5.13(6), `paper.tex:1727, 1754`). -/
theorem bSubSOne_bot_fubiniProd_finite_eq_boundingNumber :
    bSubSOne (Order.Ideal.fubiniProd (⊥ : Order.Ideal (Set ℕ)) (Order.Ideal.finite ℕ)) =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
  let I := Order.Ideal.fubiniProd (⊥ : Order.Ideal (Set ℕ)) (Order.Ideal.finite ℕ)
  let K : Order.Ideal (Set ℕ) := I.mapEquiv Nat.pairEquiv
  have hIfree : I.IsFree := Order.Ideal.isFree_bot_fubiniProd (Order.Ideal.isFree_finite ℕ)
  have hIP : I.IsPIdeal := Order.Ideal.isPIdeal_bot_fubiniProd Order.Ideal.isPIdeal_finite_nat
  have hKfree : K.IsFree := hIfree.mapEquiv Nat.pairEquiv
  have hKP : K.IsPIdeal := hIP.mapEquiv Nat.pairEquiv
  refine le_antisymm ?_ ?_
  · have hI_eq : bSubSOne I = vojtasB ((geIdealRel I).restrict (dSet I) (dSet I)) := by
      rw [← bSubSOne_mapEquiv Nat.pairEquiv I, bSubSOne_def, thm_bSubS_eq_vojtasB_ge K K K]
      exact vojtasB_geIdealRel_mapEquiv Nat.pairEquiv I I I
    have hFin_free : (Order.Ideal.finite ℕ).IsFree := Order.Ideal.isFree_finite ℕ
    have hFin_eq : (Cardinal.boundingNumber : WithTop Cardinal.{0}) =
        vojtasB ((geIdealRel (Order.Ideal.finite ℕ)).restrict
          (dSet (Order.Ideal.finite ℕ)) (dSet (Order.Ideal.finite ℕ))) := by
      rw [← bSubS_finite_eq_boundingNumber (Order.Ideal.finite ℕ),
        thm_bSubS_eq_vojtasB_ge (Order.Ideal.finite ℕ) (Order.Ideal.finite ℕ)
          (Order.Ideal.finite ℕ)]
    rw [hI_eq, hFin_eq]
    refine vojtasB_le_of_galoisTukey (fun x p ↦ x p.2) (fun y m ↦ y (0, m))
      (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x _ y _ hrel ↦ ?_)
    · simp only [VojtasRel.restrict_dom, geIdealRel_dom, univ_inter] at hx ⊢
      rw [mem_dSet_iff] at hx ⊢
      exact fun k ↦ Order.Ideal.mem_bot_fubiniProd_left_iff.mpr fun _ ↦ hx k
    · simp only [VojtasRel.restrict_ran, geIdealRel_ran, univ_inter] at hy ⊢
      rw [mem_dSet_iff] at hy ⊢
      exact fun k ↦ Order.Ideal.mem_bot_fubiniProd_left_iff.mp (hy k) 0
    · rw [VojtasRel.restrict_rel, geIdealRel_rel] at hrel ⊢
      exact Order.Ideal.mem_bot_fubiniProd_left_iff.mp hrel 0
  · have haddK : Order.Ideal.addStar K = (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
      rw [Order.Ideal.addStar_congr_equiv Nat.pairEquiv fun _ ↦ Order.Ideal.mem_mapEquiv_iff]
      exact addStar_bot_fubiniProd_finite_eq_boundingNumber
    have hbK : bSigmaOne K = (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
      rw [(cor_bSigmaOne_of_isPIdeal hKP).1, (cor_bSigmaOne_of_isPIdeal hKP).2.1, haddK, min_self]
    rw [← bSubSOne_mapEquiv Nat.pairEquiv I, ← hbK]
    exact (cor_bounds_for_bSigmaOne K).2.1 ▸ min_le_left _ _

end BotFubiniProdFinite

end Papers.arxiv_2308_09557
