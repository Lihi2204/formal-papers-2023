module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna A. Taranenko, "Products of
   multidimensional matrices, stochastic matrices, and permanents", arXiv:2303.17278,
   https://arxiv.org/abs/2303.17278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17278.Operations
public import Papers.arxiv_2303_17278.Designs
import Papers.arxiv_2303_17278.PermanentProductsAux1

/-!
# Auxiliary Lemmas for Projection, Contraction, Dot, and Circle Product Permanents

Helper definitions and lemmas for hyperplane indicator tensors, dot-product diagonals, and
partial circle-product contractions supporting `Papers.arxiv_2303_17278.PermanentProducts`.
-/

@[expose] public section

namespace Papers.arxiv_2303_17278

open Hypermatrix

/-! ### Hyperplane indicator helpers for Remarks 3 and 4 -/

/-- The `d`-dimensional `(0, 1)`-hypermatrix of order `n` supported on the hyperplane `α 0 = 0`. -/
def hyperplaneZeroMat (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) : Hypermatrix d (Fin n) ℝ :=
  fun α ↦ if α ⟨0, hd⟩ = ⟨0, hn⟩ then 1 else 0

@[simp] lemma hyperplaneZeroMat_apply (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (α : Fin d → Fin n) :
    hyperplaneZeroMat d n hd hn α = if α ⟨0, hd⟩ = ⟨0, hn⟩ then 1 else 0 := rfl

lemma isNonneg_hyperplaneZeroMat (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (hyperplaneZeroMat d n hd hn).IsNonneg :=
  (isNonneg_iff _).mpr fun α ↦ by dsimp [hyperplaneZeroMat]; split_ifs <;> norm_num

lemma permanent_hyperplaneZeroMat_eq_zero (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n) :
    (hyperplaneZeroMat d n hd (by omega)).permanent = 0 := by
  rw [permanent_def]
  refine Finset.sum_eq_zero fun D hD ↦ ?_
  rcases (isDiagonal_iff D).mp (mem_diagonals_iff.mp hD) with ⟨hcard, hdiff⟩
  have hbij : Function.Bijective (fun x : D ↦ x.1 ⟨0, hd⟩) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x₁ x₂ h ↦ Subtype.ext (by
      by_contra hne; exact hdiff x₁.1 x₁.2 x₂.1 x₂.2 hne ⟨0, hd⟩ h), by simp [hcard]⟩
  obtain ⟨⟨α, hα⟩, hα1⟩ := hbij.2 ⟨1, by omega⟩
  dsimp only at hα1
  refine Finset.prod_eq_zero hα ?_
  simp only [hyperplaneZeroMat, hα1, ite_eq_right_iff, one_ne_zero, imp_false]
  intro h
  have hv := congrArg Fin.val h
  simp at hv

/-! ### Dot-product diagonal helpers for Theorem 11 -/

/-- Equivalence `Fin n ≃ D` indexing elements of a diagonal `D` by their last coordinate. -/
noncomputable def pickLastEquiv {m n : ℕ}
    (D : Finset (Fin (m + 1) → Fin n)) (hD : IsDiagonal D) : Fin n ≃ D :=
  (Equiv.ofBijective (fun x : D ↦ x.1 (Fin.last m))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x₁ x₂ h ↦ Subtype.ext (by
        by_contra hne
        exact ((isDiagonal_iff D).mp hD).2 x₁.1 x₁.2 x₂.1 x₂.2 hne (Fin.last m) h),
       by simp [((isDiagonal_iff D).mp hD).1]⟩)).symm

lemma pickLastEquiv_apply_last {m n : ℕ}
    (D : Finset (Fin (m + 1) → Fin n)) (hD : IsDiagonal D) (k : Fin n) :
    (pickLastEquiv D hD k).1 (Fin.last m) = k :=
  Equiv.ofBijective_apply_symm_apply (fun x : D ↦ x.1 (Fin.last m)) _ k

/-- Equivalence `Fin n ≃ D` indexing elements of a diagonal `D` by their zeroth coordinate. -/
noncomputable def pickZeroEquiv {m n : ℕ}
    (D : Finset (Fin (m + 1) → Fin n)) (hD : IsDiagonal D) : Fin n ≃ D :=
  (Equiv.ofBijective (fun x : D ↦ x.1 0)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x₁ x₂ h ↦ Subtype.ext (by
        by_contra hne
        exact ((isDiagonal_iff D).mp hD).2 x₁.1 x₁.2 x₂.1 x₂.2 hne 0 h),
       by simp [((isDiagonal_iff D).mp hD).1]⟩)).symm

lemma pickZeroEquiv_apply_zero {m n : ℕ}
    (D : Finset (Fin (m + 1) → Fin n)) (hD : IsDiagonal D) (k : Fin n) :
    (pickZeroEquiv D hD k).1 0 = k :=
  Equiv.ofBijective_apply_symm_apply (fun x : D ↦ x.1 0) _ k

/-- Pair a diagonal `D_A` of `A` and a diagonal `D_B` of `B` into a diagonal of `dotProd A B`. -/
noncomputable def dotDiag {m₁ m₂ n : ℕ}
    (D_A : Finset (Fin (m₁ + 1) → Fin n)) (hA : IsDiagonal D_A)
    (D_B : Finset (Fin (m₂ + 1) → Fin n)) (hB : IsDiagonal D_B) :
    Finset (Fin (m₁ + m₂) → Fin n) :=
  Finset.univ.image fun k : Fin n ↦
    Fin.append (Fin.init (pickLastEquiv D_A hA k).1) (Fin.tail (pickZeroEquiv D_B hB k).1)

lemma dotDiag_inj {m₁ m₂ n : ℕ} (hm : 1 ≤ m₁ + m₂)
    (D_A : Finset (Fin (m₁ + 1) → Fin n)) (hA : IsDiagonal D_A)
    (D_B : Finset (Fin (m₂ + 1) → Fin n)) (hB : IsDiagonal D_B) :
    Function.Injective (fun k : Fin n ↦
      Fin.append (Fin.init (pickLastEquiv D_A hA k).1) (Fin.tail (pickZeroEquiv D_B hB k).1)) := by
  intro k₁ k₂ h
  by_contra hne
  let l₀ : Fin (m₁ + m₂) := ⟨0, hm⟩
  have hl := congrFun h l₀
  refine Fin.addCases (fun i hi ↦ ?_) (fun j hj ↦ ?_) l₀ hl
  · simp only [Fin.append_left, Fin.init] at hi
    exact ((isDiagonal_iff D_A).mp hA).2
      (pickLastEquiv D_A hA k₁).1 (pickLastEquiv D_A hA k₁).2
      (pickLastEquiv D_A hA k₂).1 (pickLastEquiv D_A hA k₂).2
      (fun heq ↦ hne ((pickLastEquiv D_A hA).injective (Subtype.ext heq))) i.castSucc hi
  · simp only [Fin.append_right, Fin.tail] at hj
    exact ((isDiagonal_iff D_B).mp hB).2
      (pickZeroEquiv D_B hB k₁).1 (pickZeroEquiv D_B hB k₁).2
      (pickZeroEquiv D_B hB k₂).1 (pickZeroEquiv D_B hB k₂).2
      (fun heq ↦ hne ((pickZeroEquiv D_B hB).injective (Subtype.ext heq))) j.succ hj

lemma dotDiag_isDiagonal {m₁ m₂ n : ℕ} (hm : 1 ≤ m₁ + m₂)
    (D_A : Finset (Fin (m₁ + 1) → Fin n)) (hA : IsDiagonal D_A)
    (D_B : Finset (Fin (m₂ + 1) → Fin n)) (hB : IsDiagonal D_B) :
    IsDiagonal (dotDiag D_A hA D_B hB) := by
  refine (isDiagonal_iff _).mpr ⟨?_, ?_⟩
  · rw [dotDiag, Finset.card_image_of_injective _ (dotDiag_inj hm D_A hA D_B hB),
      Finset.card_univ, Fintype.card_fin]
  · intro γ₁ hγ₁ γ₂ hγ₂ hne l
    rcases Finset.mem_image.mp hγ₁ with ⟨k₁, -, rfl⟩
    rcases Finset.mem_image.mp hγ₂ with ⟨k₂, -, rfl⟩
    have hkne : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
    · simp only [Fin.append_left, Fin.init]
      exact ((isDiagonal_iff D_A).mp hA).2
        (pickLastEquiv D_A hA k₁).1 (pickLastEquiv D_A hA k₁).2
        (pickLastEquiv D_A hA k₂).1 (pickLastEquiv D_A hA k₂).2
        (fun heq ↦ hkne ((pickLastEquiv D_A hA).injective (Subtype.ext heq))) i.castSucc
    · simp only [Fin.append_right, Fin.tail]
      exact ((isDiagonal_iff D_B).mp hB).2
        (pickZeroEquiv D_B hB k₁).1 (pickZeroEquiv D_B hB k₁).2
        (pickZeroEquiv D_B hB k₂).1 (pickZeroEquiv D_B hB k₂).2
        (fun heq ↦ hkne ((pickZeroEquiv D_B hB).injective (Subtype.ext heq))) j.succ

lemma dotDiag_fiber_sum_le {m₁ m₂ n : ℕ} {R : Type*}
    [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (hm : 1 ≤ m₁ + m₂)
    {A : Hypermatrix (m₁ + 1) (Fin n) R} {B : Hypermatrix (m₂ + 1) (Fin n) R}
    (hA : A.IsNonneg) (hB : B.IsNonneg) :
    A.permanent * B.permanent ≤ (dotProd A B).permanent := by
  classical
  have hdim : (m₁ + 1) + (m₂ + 1) - 2 = m₁ + m₂ := by omega
  let C : Hypermatrix (m₁ + m₂) (Fin n) R := fun γ ↦ dotProd A B (γ ∘ finCongr hdim)
  have hC_per : (dotProd A B).permanent = C.permanent := by
    have h1 : dotProd A B = fun δ ↦ C (δ ∘ finCongr hdim.symm) := funext fun δ ↦ by
      dsimp [C]; congr 1
    rw [h1, permanent_finCongr hdim.symm]
  rw [hC_per, permanent_def A, permanent_def B, permanent_def C, Finset.sum_mul_sum,
    ← Finset.sum_product']
  let P := diagonals (m₁ + 1) n ×ˢ diagonals (m₂ + 1) n
  let g : Finset (Fin (m₁ + 1) → Fin n) × Finset (Fin (m₂ + 1) → Fin n) →
      Finset (Fin (m₁ + m₂) → Fin n) := fun p ↦
    if h : IsDiagonal p.1 ∧ IsDiagonal p.2 then dotDiag p.1 h.1 p.2 h.2 else ∅
  have hg_maps : Set.MapsTo g P (diagonals (m₁ + m₂) n) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have h1 := mem_diagonals_iff.mp hp1
    have h2 := mem_diagonals_iff.mp hp2
    have hg_val : g p = dotDiag p.1 h1 p.2 h2 := by
      dsimp only [g]; exact dite_eq_left ⟨h1, h2⟩
    rw [hg_val]
    exact mem_diagonals_iff.mpr (dotDiag_isDiagonal hm p.1 h1 p.2 h2)
  rw [← Finset.sum_fiberwise_of_maps_to hg_maps]
  refine Finset.sum_le_sum fun D_C hD_C ↦ ?_
  have hDC_diag : IsDiagonal D_C := mem_diagonals_iff.mp hD_C
  let eC : Fin n ≃ D_C := (D_C.equivFinOfCardEq ((isDiagonal_iff D_C).mp hDC_diag).1).symm
  let leftP (γ : Fin (m₁ + m₂) → Fin n) : Fin m₁ → Fin n := fun i ↦ γ (Fin.castAdd m₂ i)
  let rightP (γ : Fin (m₁ + m₂) → Fin n) : Fin m₂ → Fin n := fun j ↦ γ (Fin.natAdd m₁ j)
  have happ : ∀ γ : Fin (m₁ + m₂) → Fin n, Fin.append (leftP γ) (rightP γ) = γ := fun γ ↦ by
    funext l; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l <;> simp [leftP, rightP]
  have hC_prod : ∏ γ ∈ D_C, C γ =
      ∑ σ : Fin n → Fin n, ∏ t : Fin n,
        A (Fin.snoc (leftP (eC t).1) (σ t)) * B (Fin.cons (σ t) (rightP (eC t).1)) := by
    rw [← (Fintype.prod_equiv eC (fun t ↦ C (eC t).1) (fun x : D_C ↦ C x.1)
      (fun _ ↦ rfl)).trans (Finset.prod_coe_sort D_C C)]
    have hC_expand : (∏ t : Fin n, C (eC t).1) =
        ∏ t : Fin n, ∑ k : Fin n,
          A (Fin.snoc (leftP (eC t).1) k) * B (Fin.cons k (rightP (eC t).1)) := by
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hCt : C (eC t).1 = dotProd A B (Fin.append (leftP (eC t).1) (rightP (eC t).1) ∘
          finCongr hdim) := by
        dsimp [C]; rw [happ]
      rw [hCt, dotProd_apply]
    rw [hC_expand, Fintype.prod_sum]
  rw [hC_prod]
  let idxOf (p : Finset (Fin (m₁ + 1) → Fin n) × Finset (Fin (m₂ + 1) → Fin n))
      (t : Fin n) : Fin n :=
    if h : IsDiagonal p.1 ∧ IsDiagonal p.2 then
      if hm : (eC t).1 ∈ dotDiag p.1 h.1 p.2 h.2 then
        Classical.choose (Finset.mem_image.mp hm)
      else t
    else t
  have hidx_spec : ∀ {p} (h1 : IsDiagonal p.1) (h2 : IsDiagonal p.2),
      dotDiag p.1 h1 p.2 h2 = D_C → ∀ t : Fin n,
        Fin.append (Fin.init (pickLastEquiv p.1 h1 (idxOf p t)).1)
          (Fin.tail (pickZeroEquiv p.2 h2 (idxOf p t)).1) = (eC t).1 := by
    intro p h1 h2 hDC t
    have hmem : (eC t).1 ∈ dotDiag p.1 h1 p.2 h2 := hDC ▸ (eC t).2
    have hidx_eq : idxOf p t = Classical.choose (Finset.mem_image.mp hmem) := by
      dsimp only [idxOf]
      rw [dite_eq_left ⟨h1, h2⟩, dite_eq_left hmem]
    rw [hidx_eq]
    exact (Classical.choose_spec (Finset.mem_image.mp hmem)).2
  refine Finset.sum_le_sum_of_injOn idxOf ?_ (fun _ _ ↦ Finset.mem_univ _) ?_
    (fun σ _ _ ↦ Finset.prod_nonneg fun t _ ↦
      mul_nonneg ((isNonneg_iff A).mp hA _) ((isNonneg_iff B).mp hB _))
  · intro p₁ hp₁ p₂ hp₂ hidx_eq
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, hp₁g⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hp₂g⟩
    rcases Finset.mem_product.mp hp₁P with ⟨hA₁m, hB₁m⟩
    rcases Finset.mem_product.mp hp₂P with ⟨hA₂m, hB₂m⟩
    have hA₁ := mem_diagonals_iff.mp hA₁m
    have hB₁ := mem_diagonals_iff.mp hB₁m
    have hA₂ := mem_diagonals_iff.mp hA₂m
    have hB₂ := mem_diagonals_iff.mp hB₂m
    have hDC₁ : dotDiag p₁.1 hA₁ p₁.2 hB₁ = D_C := by
      have hg₁ : g p₁ = dotDiag p₁.1 hA₁ p₁.2 hB₁ := by
        dsimp only [g]; exact dite_eq_left ⟨hA₁, hB₁⟩
      exact hg₁.symm.trans hp₁g
    have hDC₂ : dotDiag p₂.1 hA₂ p₂.2 hB₂ = D_C := by
      have hg₂ : g p₂ = dotDiag p₂.1 hA₂ p₂.2 hB₂ := by
        dsimp only [g]; exact dite_eq_left ⟨hA₂, hB₂⟩
      exact hg₂.symm.trans hp₂g
    have hidx_bij : ∀ {p} (h1 : IsDiagonal p.1) (h2 : IsDiagonal p.2),
        dotDiag p.1 h1 p.2 h2 = D_C → Function.Bijective (idxOf p) := by
      intro p h1 h2 hDC
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun t₁ t₂ ht ↦ ?_, rfl⟩
      apply eC.injective; apply Subtype.ext
      rw [← hidx_spec h1 h2 hDC t₁, ← hidx_spec h1 h2 hDC t₂, ht]
    have hrecA : ∀ {p} (h1 : IsDiagonal p.1) (h2 : IsDiagonal p.2),
        dotDiag p.1 h1 p.2 h2 = D_C →
        p.1 = Finset.univ.image fun t : Fin n ↦ Fin.snoc (leftP (eC t).1) (idxOf p t) := by
      intro p h1 h2 hDC
      have hsnoc : ∀ t : Fin n,
          Fin.snoc (leftP (eC t).1) (idxOf p t) = (pickLastEquiv p.1 h1 (idxOf p t)).1 := by
        intro t
        have h1t : leftP (eC t).1 = Fin.init (pickLastEquiv p.1 h1 (idxOf p t)).1 := by
          funext i
          have := congrFun (hidx_spec h1 h2 hDC t) (Fin.castAdd m₂ i)
          simpa [leftP] using this.symm
        calc Fin.snoc (leftP (eC t).1) (idxOf p t)
            = Fin.snoc (Fin.init (pickLastEquiv p.1 h1 (idxOf p t)).1)
                ((pickLastEquiv p.1 h1 (idxOf p t)).1 (Fin.last m₁)) := by
              rw [h1t, pickLastEquiv_apply_last]
          _ = (pickLastEquiv p.1 h1 (idxOf p t)).1 := Fin.snoc_init_self _
      ext α; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hα
        obtain ⟨k, hk⟩ := (pickLastEquiv p.1 h1).surjective ⟨α, hα⟩
        obtain ⟨t, ht⟩ := (hidx_bij h1 h2 hDC).2 k
        refine ⟨t, ?_⟩
        rw [hsnoc t, ht, hk]
      · rintro ⟨t, rfl⟩
        rw [hsnoc t]; exact (pickLastEquiv p.1 h1 (idxOf p t)).2
    have hrecB : ∀ {p} (h1 : IsDiagonal p.1) (h2 : IsDiagonal p.2),
        dotDiag p.1 h1 p.2 h2 = D_C →
        p.2 = Finset.univ.image fun t : Fin n ↦ Fin.cons (idxOf p t) (rightP (eC t).1) := by
      intro p h1 h2 hDC
      have hcons : ∀ t : Fin n,
          Fin.cons (idxOf p t) (rightP (eC t).1) = (pickZeroEquiv p.2 h2 (idxOf p t)).1 := by
        intro t
        have h2t : rightP (eC t).1 = Fin.tail (pickZeroEquiv p.2 h2 (idxOf p t)).1 := by
          funext j
          have := congrFun (hidx_spec h1 h2 hDC t) (Fin.natAdd m₁ j)
          simpa [rightP] using this.symm
        calc Fin.cons (idxOf p t) (rightP (eC t).1)
            = Fin.cons ((pickZeroEquiv p.2 h2 (idxOf p t)).1 0)
                (Fin.tail (pickZeroEquiv p.2 h2 (idxOf p t)).1) := by
              rw [h2t, pickZeroEquiv_apply_zero]
          _ = (pickZeroEquiv p.2 h2 (idxOf p t)).1 := Fin.cons_self_tail _
      ext β; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hβ
        obtain ⟨k, hk⟩ := (pickZeroEquiv p.2 h2).surjective ⟨β, hβ⟩
        obtain ⟨t, ht⟩ := (hidx_bij h1 h2 hDC).2 k
        refine ⟨t, ?_⟩
        rw [hcons t, ht, hk]
      · rintro ⟨t, rfl⟩
        rw [hcons t]; exact (pickZeroEquiv p.2 h2 (idxOf p t)).2
    exact Prod.ext
      ((hrecA hA₁ hB₁ hDC₁).trans (by rw [hidx_eq]; exact (hrecA hA₂ hB₂ hDC₂).symm))
      ((hrecB hA₁ hB₁ hDC₁).trans (by rw [hidx_eq]; exact (hrecB hA₂ hB₂ hDC₂).symm))
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hpg⟩
    rcases Finset.mem_product.mp hpP with ⟨hAm, hBm⟩
    have hA1 := mem_diagonals_iff.mp hAm
    have hB1 := mem_diagonals_iff.mp hBm
    have hDC : dotDiag p.1 hA1 p.2 hB1 = D_C := by
      have hg0 : g p = dotDiag p.1 hA1 p.2 hB1 := by
        dsimp only [g]; exact dite_eq_left ⟨hA1, hB1⟩
      exact hg0.symm.trans hpg
    have hbij : Function.Bijective (idxOf p) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun t₁ t₂ ht ↦ ?_, rfl⟩
      apply eC.injective; apply Subtype.ext
      rw [← hidx_spec hA1 hB1 hDC t₁, ← hidx_spec hA1 hB1 hDC t₂, ht]
    have heqA : (∏ α ∈ p.1, A α) = ∏ t : Fin n, A (Fin.snoc (leftP (eC t).1) (idxOf p t)) := by
      rw [← (Fintype.prod_equiv (pickLastEquiv p.1 hA1)
        (fun k ↦ A (pickLastEquiv p.1 hA1 k).1) (fun x : p.1 ↦ A x.1) (fun _ ↦ rfl)).trans
        (Finset.prod_coe_sort p.1 A)]
      rw [← Fintype.prod_bijective (idxOf p) hbij _ _ fun t ↦ ?_]
      congr 1
      have h1t : leftP (eC t).1 = Fin.init (pickLastEquiv p.1 hA1 (idxOf p t)).1 := by
        funext i
        have := congrFun (hidx_spec hA1 hB1 hDC t) (Fin.castAdd m₂ i)
        simpa [leftP] using this.symm
      calc Fin.snoc (leftP (eC t).1) (idxOf p t)
          = Fin.snoc (Fin.init (pickLastEquiv p.1 hA1 (idxOf p t)).1)
              ((pickLastEquiv p.1 hA1 (idxOf p t)).1 (Fin.last m₁)) := by
            rw [h1t, pickLastEquiv_apply_last]
        _ = (pickLastEquiv p.1 hA1 (idxOf p t)).1 := Fin.snoc_init_self _
    have heqB : (∏ β ∈ p.2, B β) = ∏ t : Fin n, B (Fin.cons (idxOf p t) (rightP (eC t).1)) := by
      rw [← (Fintype.prod_equiv (pickZeroEquiv p.2 hB1)
        (fun k ↦ B (pickZeroEquiv p.2 hB1 k).1) (fun x : p.2 ↦ B x.1) (fun _ ↦ rfl)).trans
        (Finset.prod_coe_sort p.2 B)]
      rw [← Fintype.prod_bijective (idxOf p) hbij _ _ fun t ↦ ?_]
      congr 1
      have h2t : rightP (eC t).1 = Fin.tail (pickZeroEquiv p.2 hB1 (idxOf p t)).1 := by
        funext j
        have := congrFun (hidx_spec hA1 hB1 hDC t) (Fin.natAdd m₁ j)
        simpa [rightP] using this.symm
      calc Fin.cons (idxOf p t) (rightP (eC t).1)
          = Fin.cons ((pickZeroEquiv p.2 hB1 (idxOf p t)).1 0)
              (Fin.tail (pickZeroEquiv p.2 hB1 (idxOf p t)).1) := by
            rw [h2t, pickZeroEquiv_apply_zero]
        _ = (pickZeroEquiv p.2 hB1 (idxOf p t)).1 := Fin.cons_self_tail _
    rw [heqA, heqB, ← Finset.prod_mul_distrib]

/-! ### Partial circle-product induction helpers for Corollary 1 -/

/-- Partial `k`-step circle product contracting the first `k` tail modes of `A` with `B`. -/
def partialCircle {R : Type*} [CommSemiring R] {n : ℕ}
    (r m k : ℕ) (_hk : k ≤ r)
    (A : Hypermatrix (r + 1) (Fin n) R) (B : Hypermatrix (m + 1) (Fin n) R) :
    Hypermatrix (k * m + (r - k) + 1) (Fin n) R :=
  fun γ ↦
    ∑ u : Fin k → Fin n,
      A (Fin.cons (γ 0)
        (Fin.append u (fun i : Fin (r - k) ↦ γ (Fin.natAdd (k * m) i).succ) ∘
          finCongr (by omega))) *
      ∏ j : Fin k,
        B (Fin.cons (u j)
          (fun l : Fin m ↦ γ (Fin.castAdd (r - k) (finProdFinEquiv (j, l))).succ))

lemma partialCircle_apply {R : Type*} [CommSemiring R] {n : ℕ}
    (r m k : ℕ) (hk : k ≤ r)
    (A : Hypermatrix (r + 1) (Fin n) R) (B : Hypermatrix (m + 1) (Fin n) R)
    (γ : Fin (k * m + (r - k) + 1) → Fin n) :
    partialCircle r m k hk A B γ =
      ∑ u : Fin k → Fin n,
        A (Fin.cons (γ 0)
          (Fin.append u (fun i : Fin (r - k) ↦ γ (Fin.natAdd (k * m) i).succ) ∘
            finCongr (by omega))) *
        ∏ j : Fin k,
          B (Fin.cons (u j)
            (fun l : Fin m ↦ γ (Fin.castAdd (r - k) (finProdFinEquiv (j, l))).succ)) := rfl

/-- Cyclic shift permutation on `Fin (r + 1)` fixing `0` and rotating `1, ..., r`. -/
def cycleTailPerm (r : ℕ) (hr : 0 < r) : Equiv.Perm (Fin (r + 1)) where
  toFun := Fin.cases 0 (fun q ↦
    if h : q.1 + 1 < r then ⟨q.1 + 2, by omega⟩ else ⟨1, by omega⟩)
  invFun := Fin.cases 0 (fun q ↦
    if h : q.1 = 0 then ⟨r, by omega⟩ else ⟨q.1, by omega⟩)
  left_inv p := by
    refine Fin.cases (by dsimp only [Fin.cases_zero]) (fun q ↦ ?_) p
    dsimp only [Fin.cases_succ]
    split_ifs with h
    · have hsucc : (⟨q.1 + 2, by omega⟩ : Fin (r + 1)) =
          (⟨q.1 + 1, by omega⟩ : Fin r).succ := rfl
      rw [hsucc, Fin.cases_succ, dite_eq_right (by simp)]
      ext; rfl
    · have hsucc : (⟨1, by omega⟩ : Fin (r + 1)) = (⟨0, hr⟩ : Fin r).succ := rfl
      rw [hsucc, Fin.cases_succ]
      simp only [↓reduceDIte]
      ext; simp; omega
  right_inv p := by
    refine Fin.cases (by dsimp only [Fin.cases_zero]) (fun q ↦ ?_) p
    dsimp only [Fin.cases_succ]
    split_ifs with h
    · have hsucc : (⟨r, by omega⟩ : Fin (r + 1)) = (⟨r - 1, by omega⟩ : Fin r).succ := by
        ext; simp; omega
      rw [hsucc, Fin.cases_succ, dite_eq_right (by simp; omega)]
      ext; simp; omega
    · have hsucc : (⟨q.1, by omega⟩ : Fin (r + 1)) = (⟨q.1 - 1, by omega⟩ : Fin r).succ := by
        ext; simp; omega
      rw [hsucc, Fin.cases_succ, dite_eq_left (by simp; omega)]
      ext; simp; omega

/-- Coordinate permutation aligning one step of `partialCircle` with `dotProd`. -/
def partialCircleStepPerm (r m k : ℕ) (_hk : k < r) :
    Equiv.Perm (Fin ((k + 1) * m + (r - (k + 1)) + 1)) where
  toFun p :=
    have hmul : (k + 1) * m = k * m + m := Nat.succ_mul k m
    Fin.cases (motive := fun _ ↦ Fin ((k + 1) * m + (r - (k + 1)) + 1))
      ⟨0, by omega⟩ (fun q ↦
        have hq : q.1 < m + (k * m + (r - (k + 1))) :=
          lt_of_lt_of_eq q.2 (by rw [hmul]; omega)
        if h1 : q.1 < m then
          ⟨k * m + (r - (k + 1)) + q.1 + 1, by
            have hlt : k * m + (r - (k + 1)) + q.1 + 1 < m + (k * m + (r - (k + 1))) + 1 := by
              omega
            calc k * m + (r - (k + 1)) + q.1 + 1
                < m + (k * m + (r - (k + 1))) + 1 := hlt
              _ = (k + 1) * m + (r - (k + 1)) + 1 := by rw [hmul]; omega⟩
        else
          ⟨q.1 - m + 1, by
            have hlt : q.1 - m + 1 < m + (k * m + (r - (k + 1))) + 1 := by omega
            calc q.1 - m + 1
                < m + (k * m + (r - (k + 1))) + 1 := hlt
              _ = (k + 1) * m + (r - (k + 1)) + 1 := by rw [hmul]; omega⟩) p
  invFun p :=
    have hmul : (k + 1) * m = k * m + m := Nat.succ_mul k m
    Fin.cases (motive := fun _ ↦ Fin ((k + 1) * m + (r - (k + 1)) + 1))
      ⟨0, by omega⟩ (fun q ↦
        have hq : q.1 < (k * m + (r - (k + 1))) + m :=
          lt_of_lt_of_eq q.2 (by rw [hmul]; omega)
        if h1 : q.1 < k * m + (r - (k + 1)) then
          ⟨q.1 + m + 1, by
            have hlt : q.1 + m + 1 < (k * m + (r - (k + 1))) + m + 1 := by omega
            calc q.1 + m + 1
                < (k * m + (r - (k + 1))) + m + 1 := hlt
              _ = (k + 1) * m + (r - (k + 1)) + 1 := by rw [hmul]; omega⟩
        else
          ⟨q.1 - (k * m + (r - (k + 1))) + 1, by
            have hlt : q.1 - (k * m + (r - (k + 1))) + 1 < (k * m + (r - (k + 1))) + m + 1 := by
              omega
            calc q.1 - (k * m + (r - (k + 1))) + 1
                < (k * m + (r - (k + 1))) + m + 1 := hlt
              _ = (k + 1) * m + (r - (k + 1)) + 1 := by rw [hmul]; omega⟩) p
  left_inv p := by
    have hmul : (k + 1) * m = k * m + m := Nat.succ_mul k m
    dsimp only
    refine Fin.cases ?_ (fun q ↦ ?_) p
    · dsimp only [Fin.cases_zero]; rfl
    · have hq : q.1 < m + (k * m + (r - (k + 1))) :=
        lt_of_lt_of_eq q.2 (by rw [hmul]; omega)
      dsimp only [Fin.cases_succ]
      split_ifs with h1
      · have hsucc : (⟨k * m + (r - (k + 1)) + q.1 + 1, by
            have hlt : k * m + (r - (k + 1)) + q.1 + 1 < m + (k * m + (r - (k + 1))) + 1 := by
              omega
            calc k * m + (r - (k + 1)) + q.1 + 1
                < m + (k * m + (r - (k + 1))) + 1 := hlt
              _ = (k + 1) * m + (r - (k + 1)) + 1 := by rw [hmul]; omega⟩ :
            Fin ((k + 1) * m + (r - (k + 1)) + 1)) =
            (⟨k * m + (r - (k + 1)) + q.1, by
              have hlt : k * m + (r - (k + 1)) + q.1 < m + (k * m + (r - (k + 1))) := by omega
              calc k * m + (r - (k + 1)) + q.1
                  < m + (k * m + (r - (k + 1))) := hlt
                _ = (k + 1) * m + (r - (k + 1)) := by rw [hmul]; omega⟩ :
              Fin ((k + 1) * m + (r - (k + 1)))).succ := rfl
        rw [hsucc, Fin.cases_succ, dite_eq_right (by simp)]
        ext; simp
      · have hsucc : (⟨q.1 - m + 1, by
            have hlt : q.1 - m + 1 < m + (k * m + (r - (k + 1))) + 1 := by omega
            calc q.1 - m + 1
                < m + (k * m + (r - (k + 1))) + 1 := hlt
              _ = (k + 1) * m + (r - (k + 1)) + 1 := by rw [hmul]; omega⟩ :
            Fin ((k + 1) * m + (r - (k + 1)) + 1)) =
            (⟨q.1 - m, by
              have hlt : q.1 - m < m + (k * m + (r - (k + 1))) := by omega
              calc q.1 - m
                  < m + (k * m + (r - (k + 1))) := hlt
                _ = (k + 1) * m + (r - (k + 1)) := by rw [hmul]; omega⟩ :
              Fin ((k + 1) * m + (r - (k + 1)))).succ := rfl
        rw [hsucc, Fin.cases_succ, dite_eq_left (by simp; omega)]
        ext; simp; omega
  right_inv p := by
    have hmul : (k + 1) * m = k * m + m := Nat.succ_mul k m
    dsimp only
    refine Fin.cases ?_ (fun q ↦ ?_) p
    · dsimp only [Fin.cases_zero]; rfl
    · have hq : q.1 < (k * m + (r - (k + 1))) + m :=
        lt_of_lt_of_eq q.2 (by rw [hmul]; omega)
      dsimp only [Fin.cases_succ]
      split_ifs with h1
      · have hsucc : (⟨q.1 + m + 1, by
            have hlt : q.1 + m + 1 < (k * m + (r - (k + 1))) + m + 1 := by omega
            calc q.1 + m + 1
                < (k * m + (r - (k + 1))) + m + 1 := hlt
              _ = (k + 1) * m + (r - (k + 1)) + 1 := by rw [hmul]; omega⟩ :
            Fin ((k + 1) * m + (r - (k + 1)) + 1)) =
            (⟨q.1 + m, by
              have hlt : q.1 + m < (k * m + (r - (k + 1))) + m := by omega
              calc q.1 + m
                  < (k * m + (r - (k + 1))) + m := hlt
                _ = (k + 1) * m + (r - (k + 1)) := by rw [hmul]; omega⟩ :
              Fin ((k + 1) * m + (r - (k + 1)))).succ := rfl
        rw [hsucc, Fin.cases_succ, dite_eq_right (by simp)]
        ext; simp
      · have hsucc : (⟨q.1 - (k * m + (r - (k + 1))) + 1, by
            have hlt : q.1 - (k * m + (r - (k + 1))) + 1 < (k * m + (r - (k + 1))) + m + 1 := by
              omega
            calc q.1 - (k * m + (r - (k + 1))) + 1
                < (k * m + (r - (k + 1))) + m + 1 := hlt
              _ = (k + 1) * m + (r - (k + 1)) + 1 := by rw [hmul]; omega⟩ :
            Fin ((k + 1) * m + (r - (k + 1)) + 1)) =
            (⟨q.1 - (k * m + (r - (k + 1))), by
              have hlt : q.1 - (k * m + (r - (k + 1))) < (k * m + (r - (k + 1))) + m := by omega
              calc q.1 - (k * m + (r - (k + 1)))
                  < (k * m + (r - (k + 1))) + m := hlt
                _ = (k + 1) * m + (r - (k + 1)) := by rw [hmul]; omega⟩ :
              Fin ((k + 1) * m + (r - (k + 1)))).succ := rfl
        rw [hsucc, Fin.cases_succ, dite_eq_left (by simp; omega)]
        ext; simp; omega

lemma partialCircle_succ_eq_dotProd_perm {R : Type*} [CommSemiring R] {n : ℕ}
    (r m k : ℕ) (hk : k < r) (hm : 1 ≤ m)
    (A : Hypermatrix (r + 1) (Fin n) R) (B : Hypermatrix (m + 1) (Fin n) R) :
    partialCircle r m (k + 1) (by omega) (fun α ↦ A (α ∘ cycleTailPerm r (by omega))) B =
      fun γ ↦ dotProd (partialCircle r m k (by omega) A B) B
        (γ ∘ (partialCircleStepPerm r m k hk).symm ∘ finCongr (by
          have : (k + 1) * m = k * m + m := Nat.succ_mul k m; omega)) := by
  funext γ
  have hmul : (k + 1) * m = k * m + m := Nat.succ_mul k m
  have hrk : r - k = (r - (k + 1)) + 1 := by omega
  let δ : Fin ((k * m + (r - k) + 1) + (m + 1) - 2) → Fin n :=
    γ ∘ (partialCircleStepPerm r m k hk).symm ∘ finCongr (by omega)
  let α : Fin (k * m + (r - k)) → Fin n := fun i ↦ δ ⟨i.1, by omega⟩
  let β : Fin m → Fin n := fun l ↦ δ ⟨(k * m + (r - k)) + l.1, by omega⟩
  have hδ_eq : δ = Fin.append α β ∘ finCongr (by omega) := by
    funext l
    simp only [Function.comp_apply, finCongr_apply]
    by_cases hlt : l.1 < k * m + (r - k)
    · have hl : Fin.cast (by omega :
          (k * m + (r - k) + 1) + (m + 1) - 2 = (k * m + (r - k)) + m) l =
          Fin.castAdd m ⟨l.1, hlt⟩ := Fin.ext rfl
      rw [hl, Fin.append_left]
    · have hl : Fin.cast (by omega :
          (k * m + (r - k) + 1) + (m + 1) - 2 = (k * m + (r - k)) + m) l =
          Fin.natAdd (k * m + (r - k)) ⟨l.1 - (k * m + (r - k)), by omega⟩ := by
        ext; simp; omega
      rw [hl, Fin.append_right]; dsimp [β]; congr 1; ext; dsimp only; omega
  have hδ_val : δ = γ ∘ (partialCircleStepPerm r m k hk).symm ∘ finCongr (by omega) := rfl
  rw [← hδ_val, hδ_eq, dotProd_apply]
  simp only [partialCircle]
  let eU : (Fin (k + 1) → Fin n) ≃ Fin n × (Fin k → Fin n) :=
    (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin n)).symm
  have hsum_split :
      (∑ u : Fin (k + 1) → Fin n,
        A ((Fin.cons (γ 0)
          (Fin.append u (fun i : Fin (r - (k + 1)) ↦ γ (Fin.natAdd ((k + 1) * m) i).succ) ∘
            finCongr (by omega))) ∘ cycleTailPerm r (by omega)) *
        ∏ j : Fin (k + 1), B (Fin.cons (u j)
          (fun l : Fin m ↦ γ (Fin.castAdd (r - (k + 1)) (finProdFinEquiv (j, l))).succ))) =
      ∑ x : Fin n, ∑ u' : Fin k → Fin n,
        (A (Fin.cons ((Fin.snoc (α := fun _ ↦ Fin n) α x) 0)
          (Fin.append u' (fun i : Fin (r - k) ↦
              (Fin.snoc (α := fun _ ↦ Fin n) α x) (Fin.natAdd (k * m) i).succ) ∘
            finCongr (by omega))) *
        ∏ j : Fin k, B (Fin.cons (u' j)
          (fun l : Fin m ↦
            (Fin.snoc (α := fun _ ↦ Fin n) α x)
              (Fin.castAdd (r - k) (finProdFinEquiv (j, l))).succ))) *
        B (Fin.cons x β) := by
    conv_rhs => rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eU _ _ fun u ↦ ?_
    have hu0 : (eU u).1 = u 0 := rfl
    have hu2 : (eU u).2 = Fin.tail u := rfl
    have hA_arg :
        (Fin.cons (γ 0)
          (Fin.append u (fun i : Fin (r - (k + 1)) ↦ γ (Fin.natAdd ((k + 1) * m) i).succ) ∘
            finCongr (by omega : r = (k + 1) + (r - (k + 1))))) ∘ cycleTailPerm r (by omega) =
        Fin.cons ((Fin.snoc (α := fun _ ↦ Fin n) α (u 0)) 0)
          (Fin.append (Fin.tail u)
            (fun i : Fin (r - k) ↦
              (Fin.snoc (α := fun _ ↦ Fin n) α (u 0)) (Fin.natAdd (k * m) i).succ) ∘
            finCongr (by omega : r = k + (r - k))) := by
      funext idx
      refine Fin.cases ?_ (fun s ↦ ?_) idx
      · simp only [Function.comp_apply, cycleTailPerm, Equiv.coe_fn_mk, Fin.cases_zero,
          Fin.cons_zero]
        have hz : 0 < k * m + (r - k) := Nat.add_pos_right _ (Nat.sub_pos_of_lt hk)
        have h0 : (0 : Fin (k * m + (r - k) + 1)) =
            (Fin.castSucc (⟨0, hz⟩ : Fin (k * m + (r - k)))) := rfl
        rw [h0, Fin.snoc_castSucc]
        simp only [α, δ, Function.comp_apply, finCongr_apply, partialCircleStepPerm,
          Equiv.coe_fn_symm_mk]
        exact congrArg γ (Fin.ext rfl)
      · simp only [Function.comp_apply, cycleTailPerm, Equiv.coe_fn_mk, Fin.cases_succ,
          Fin.cons_succ, finCongr_apply]
        split_ifs with hsr
        · have hsucc2 : (⟨s.1 + 2, by omega⟩ : Fin (r + 1)) =
              (⟨s.1 + 1, hsr⟩ : Fin r).succ := rfl
          rw [hsucc2, Fin.cons_succ]
          simp only [Function.comp_apply, finCongr_apply]
          have hlhs : Fin.cast (by omega : r = (k + 1) + (r - (k + 1)))
              (⟨s.1 + 1, hsr⟩ : Fin r) =
              if hs : s.1 + 1 < k + 1 then
                Fin.castAdd (r - (k + 1)) ⟨s.1 + 1, hs⟩
              else
                Fin.natAdd (k + 1) ⟨s.1 + 1 - (k + 1), by omega⟩ := by
            split_ifs <;> ext <;> simp; omega
          by_cases hsk : s.1 < k
          · have hsk1 : s.1 + 1 < k + 1 := by omega
            rw [hlhs, dite_eq_left hsk1, Fin.append_left]
            have hrhs : Fin.cast (by omega : r = k + (r - k)) s =
                Fin.castAdd (r - k) ⟨s.1, hsk⟩ := Fin.ext rfl
            rw [hrhs, Fin.append_left, Fin.tail]
            exact congrArg u (Fin.ext rfl)
          · have hsk1 : ¬(s.1 + 1 < k + 1) := by omega
            rw [hlhs, dite_eq_right hsk1, Fin.append_right]
            have hrhs : Fin.cast (by omega : r = k + (r - k)) s =
                Fin.natAdd k ⟨s.1 - k, by omega⟩ := by ext; simp; omega
            rw [hrhs, Fin.append_right]
            have hlt_s : (s.1 - k) + 1 < r - k := by omega
            have hnotlast : (Fin.natAdd (k * m) (⟨s.1 - k, by omega⟩ : Fin (r - k))).succ =
                (Fin.castSucc (⟨k * m + (s.1 - k) + 1,
                  Nat.add_lt_add_left hlt_s (k * m)⟩ : Fin (k * m + (r - k))) :
                  Fin (k * m + (r - k) + 1)) := rfl
            rw [hnotlast, Fin.snoc_castSucc]
            simp only [α, δ, Function.comp_apply, finCongr_apply, partialCircleStepPerm,
              Equiv.coe_fn_symm_mk]
            have hcast : Fin.cast (by rw [hmul, hrk]; omega :
                (k * m + (r - k) + 1) + (m + 1) - 2 = (k + 1) * m + (r - (k + 1)) + 1)
                ⟨k * m + (s.1 - k) + 1, by omega⟩ =
                (⟨k * m + (s.1 - k), by
                  have hlt : k * m + (s.1 - k) < k * m + m + (r - (k + 1)) := by omega
                  calc k * m + (s.1 - k)
                      < k * m + m + (r - (k + 1)) := hlt
                    _ = (k + 1) * m + (r - (k + 1)) := by rw [hmul]⟩ :
                  Fin ((k + 1) * m + (r - (k + 1)))).succ := Fin.ext rfl
            rw [hcast, Fin.cases_succ, dite_eq_left (by dsimp only; omega)]
            congr 1; ext; simp; omega
        · have hsucc1 : (⟨1, by omega⟩ : Fin (r + 1)) = (⟨0, by omega⟩ : Fin r).succ := rfl
          rw [hsucc1, Fin.cons_succ]
          simp only [Function.comp_apply, finCongr_apply]
          have hlhs : Fin.cast (by omega : r = (k + 1) + (r - (k + 1))) (⟨0, by omega⟩ : Fin r) =
              Fin.castAdd (r - (k + 1)) ⟨0, by omega⟩ := Fin.ext rfl
          rw [hlhs, Fin.append_left]
          have hrhs : Fin.cast (by omega : r = k + (r - k)) s =
              Fin.natAdd k ⟨r - 1 - k, by omega⟩ := by ext; simp; omega
          rw [hrhs, Fin.append_right]
          have hlast : (Fin.natAdd (k * m) (⟨r - 1 - k, by omega⟩ : Fin (r - k))).succ =
              Fin.last (k * m + (r - k)) := by ext; simp; omega
          rw [hlast, Fin.snoc_last]
          exact congrArg u (Fin.ext rfl)
    rw [hu0, hu2, hA_arg, Fin.prod_univ_succ, mul_comm (B _), ← mul_assoc]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1; congr 1; funext l
      have hlt_jl : (finProdFinEquiv (j, l)).1 + 1 < k * m + (r - k) := by
        have := (finProdFinEquiv (j, l)).2; omega
      let idx0 : Fin (k * m + (r - k)) := ⟨(finProdFinEquiv (j, l)).1 + 1, hlt_jl⟩
      have hnotlast : (Fin.castAdd (r - k) (finProdFinEquiv (j, l))).succ =
          Fin.castSucc idx0 := by
        ext; simp [idx0]
      rw [hnotlast, Fin.snoc_castSucc]
      simp only [α, δ, Function.comp_apply, finCongr_apply, partialCircleStepPerm,
        Equiv.coe_fn_symm_mk, idx0]
      have hcast : Fin.cast (by rw [hmul, hrk]; omega :
          (k * m + (r - k) + 1) + (m + 1) - 2 = (k + 1) * m + (r - (k + 1)) + 1)
          ⟨(finProdFinEquiv (j, l)).1 + 1, by omega⟩ =
          (⟨(finProdFinEquiv (j, l)).1, by
            have := (finProdFinEquiv (j, l)).2
            have hlt : (finProdFinEquiv (j, l)).1 < k * m + m + (r - (k + 1)) := by omega
            calc (finProdFinEquiv (j, l)).1
                < k * m + m + (r - (k + 1)) := hlt
              _ = (k + 1) * m + (r - (k + 1)) := by rw [hmul]⟩ :
            Fin ((k + 1) * m + (r - (k + 1)))).succ := Fin.ext rfl
      rw [hcast, Fin.cases_succ,
        dite_eq_left (by have := (finProdFinEquiv (j, l)).2; dsimp only; omega)]
      congr 1; ext
      simp only [Fin.val_succ, Fin.val_castAdd, finProdFinEquiv, Equiv.coe_fn_mk, Nat.mul_add]
      omega
    · congr 1; congr 1; funext l
      simp only [β, δ, Function.comp_apply, finCongr_apply, partialCircleStepPerm,
        Equiv.coe_fn_symm_mk]
      have hcast : Fin.cast (by rw [hmul, hrk]; omega :
          (k * m + (r - k) + 1) + (m + 1) - 2 = (k + 1) * m + (r - (k + 1)) + 1)
          ⟨(k * m + (r - k)) + l.1, by have hl : l.1 < m := l.2; omega⟩ =
          (⟨k * m + (r - (k + 1)) + l.1, by
            have hl : l.1 < m := l.2
            have hlt : k * m + (r - (k + 1)) + l.1 < k * m + m + (r - (k + 1)) := by omega
            calc k * m + (r - (k + 1)) + l.1
                < k * m + m + (r - (k + 1)) := hlt
              _ = (k + 1) * m + (r - (k + 1)) := by rw [hmul]⟩ :
            Fin ((k + 1) * m + (r - (k + 1)))).succ := by
        ext; simp; omega
      rw [hcast, Fin.cases_succ]
      congr 1; ext
      simp only [Fin.val_succ, Fin.val_castAdd, Fin.val_zero, finProdFinEquiv, Equiv.coe_fn_mk]
      split_ifs <;> simp; omega
  rw [hsum_split]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_mul]

end Papers.arxiv_2303_17278
